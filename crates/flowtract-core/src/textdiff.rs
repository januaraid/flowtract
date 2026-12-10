//! The difference of two texts, by line and within changed lines.
//!
//! An aid to reading a change: which lines of the older text are gone, which lines of
//! the newer text are new, and which characters differ in a line that was replaced.
//! Both texts are shown in full by the views built on it; nothing is decided from it.

/// One row of a side-by-side comparison.
#[derive(Debug, Clone, PartialEq)]
pub enum Row {
    /// The same line in both texts: line numbers (from 1) in the old and the new text.
    Same(usize, usize),
    /// A line of the old text replaced by a line of the new text.
    Changed(usize, usize),
    /// A line only in the old text.
    Removed(usize),
    /// A line only in the new text.
    Added(usize),
}

/// The longest common subsequence of two sequences, as pairs of positions.
fn lcs<T: PartialEq>(a: &[T], b: &[T]) -> Vec<(usize, usize)> {
    let (n, m) = (a.len(), b.len());
    // lengths of the longest common subsequence of the suffixes
    let mut t = vec![0u32; (n + 1) * (m + 1)];
    for i in (0..n).rev() {
        for j in (0..m).rev() {
            t[i * (m + 1) + j] = if a[i] == b[j] {
                t[(i + 1) * (m + 1) + j + 1] + 1
            } else {
                t[(i + 1) * (m + 1) + j].max(t[i * (m + 1) + j + 1])
            };
        }
    }
    let mut out = Vec::new();
    let (mut i, mut j) = (0, 0);
    while i < n && j < m {
        if a[i] == b[j] {
            out.push((i, j));
            i += 1;
            j += 1;
        } else if t[(i + 1) * (m + 1) + j] >= t[i * (m + 1) + j + 1] {
            i += 1;
        } else {
            j += 1;
        }
    }
    out
}

/// Above this many cells the table of `lcs` is not built; the texts are then compared
/// only at their common beginning and end.
const CELLS: usize = 6_000_000;

/// Common pairs of two sequences: common beginning, common end, and between them the
/// longest common subsequence if it is small enough to compute.
fn common<T: PartialEq>(a: &[T], b: &[T]) -> Vec<(usize, usize)> {
    let mut pre = 0;
    while pre < a.len() && pre < b.len() && a[pre] == b[pre] {
        pre += 1;
    }
    let mut suf = 0;
    while suf < a.len() - pre && suf < b.len() - pre && a[a.len() - 1 - suf] == b[b.len() - 1 - suf] {
        suf += 1;
    }
    let (ma, mb) = (&a[pre..a.len() - suf], &b[pre..b.len() - suf]);
    let mut out: Vec<(usize, usize)> = (0..pre).map(|i| (i, i)).collect();
    if (ma.len() + 1).saturating_mul(mb.len() + 1) <= CELLS {
        out.extend(lcs(ma, mb).into_iter().map(|(i, j)| (i + pre, j + pre)));
    }
    out.extend((0..suf).map(|k| (a.len() - suf + k, b.len() - suf + k)));
    out
}

/// The rows of the comparison of two texts, line by line.
pub fn rows(old: &[&str], new: &[&str]) -> Vec<Row> {
    let mut out = Vec::new();
    let (mut i, mut j) = (0, 0);
    let flush = |out: &mut Vec<Row>, i: usize, j: usize, ti: usize, tj: usize| {
        // removed and added lines between two common lines: paired in order
        let (r, a) = (ti - i, tj - j);
        for k in 0..r.min(a) {
            out.push(Row::Changed(i + k + 1, j + k + 1));
        }
        for k in r.min(a)..r {
            out.push(Row::Removed(i + k + 1));
        }
        for k in r.min(a)..a {
            out.push(Row::Added(j + k + 1));
        }
    };
    for (ci, cj) in common(old, new) {
        flush(&mut out, i, j, ci, cj);
        out.push(Row::Same(ci + 1, cj + 1));
        i = ci + 1;
        j = cj + 1;
    }
    flush(&mut out, i, j, old.len(), new.len());
    out
}

/// For a replaced line: for each character of the old and of the new line, whether it
/// is part of what differs.
pub fn within(old: &str, new: &str) -> (Vec<bool>, Vec<bool>) {
    let a: Vec<char> = old.chars().collect();
    let b: Vec<char> = new.chars().collect();
    let mut da = vec![true; a.len()];
    let mut db = vec![true; b.len()];
    for (i, j) in common(&a, &b) {
        da[i] = false;
        db[j] = false;
    }
    (da, db)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rows_cover_both_texts() {
        let old = ["a", "b", "c", "d"];
        let new = ["a", "x", "c", "e", "f"];
        let r = rows(&old, &new);
        assert_eq!(r, [Row::Same(1, 1), Row::Changed(2, 2), Row::Same(3, 3), Row::Changed(4, 4), Row::Added(5)]);
        let (da, db) = within("total = 1", "total ≤ 12");
        assert_eq!(da.iter().filter(|x| **x).count(), 1);
        assert_eq!(db.iter().filter(|x| **x).count(), 2);
    }
}
