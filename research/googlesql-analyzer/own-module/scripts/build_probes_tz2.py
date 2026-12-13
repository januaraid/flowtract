"""Writes probes-tz2/cases.json: statements around time zones for the comparison of the tz-carrying module with a native
build of the official source (research material, no expectations: the two builds are compared with each other).

Every "moment" below (a date-time text with a zone, an offset or nothing) is put into five shapes:
  lit    SELECT TIMESTAMP '<m>'
  cast   SELECT CAST('<m>' AS TIMESTAMP)
  safe   SELECT SAFE_CAST('<m>' AS TIMESTAMP)
  nest   SELECT CAST(SAFE_CAST('<m>' AS TIMESTAMP) AS STRING)        -- no TIMESTAMP node survives folding
  cmp    SELECT ordered_at < '<m>' FROM raw.orders                    -- STRING literal coerced to TIMESTAMP
plus statements whose folded value depends on the default time zone of the request.

usage: build_probes_tz2.py <out dir>
"""
import json
import os
import sys

MOMENTS = [
    # (id, category, text)
    # named zones, ordinary instants
    ("tokyo", "named", "2026-01-01 00:00:00 Asia/Tokyo"),
    ("newyork", "named", "2026-01-01 00:00:00 America/New_York"),
    ("london_summer", "named", "2026-07-01 12:00:00 Europe/London"),
    ("lord_howe", "named", "2026-01-15 12:00:00 Australia/Lord_Howe"),
    ("kathmandu", "named", "2026-01-01 00:00:00 Asia/Kathmandu"),
    ("chatham", "named", "2026-01-01 00:00:00 Pacific/Chatham"),
    ("st_johns", "named", "2026-07-01 00:00:00 America/St_Johns"),
    ("casablanca", "named", "2026-03-01 12:00:00 Africa/Casablanca"),
    ("dublin_winter", "named", "2026-01-01 12:00:00 Europe/Dublin"),
    ("kiritimati", "named", "2026-01-01 00:00:00 Pacific/Kiritimati"),
    ("sao_paulo", "named", "2026-12-01 12:00:00 America/Sao_Paulo"),
    ("micros", "named", "2026-06-30 23:59:59.999999 Asia/Tokyo"),
    # daylight saving transitions: gap and overlap
    ("ny_gap", "dst", "2026-03-08 02:30:00 America/New_York"),
    ("ny_before_gap", "dst", "2026-03-08 01:59:59.999999 America/New_York"),
    ("ny_after_gap", "dst", "2026-03-08 03:00:00 America/New_York"),
    ("ny_overlap", "dst", "2026-11-01 01:30:00 America/New_York"),
    ("ny_after_overlap", "dst", "2026-11-01 02:00:00 America/New_York"),
    ("london_gap", "dst", "2026-03-29 01:30:00 Europe/London"),
    ("london_overlap", "dst", "2026-10-25 01:30:00 Europe/London"),
    ("lord_howe_gap", "dst", "2026-10-04 02:15:00 Australia/Lord_Howe"),
    ("lord_howe_overlap", "dst", "2026-04-05 01:45:00 Australia/Lord_Howe"),
    ("sydney_gap", "dst", "2026-10-04 02:30:00 Australia/Sydney"),
    ("la_gap", "dst", "2026-03-08 02:30:00 America/Los_Angeles"),
    ("casablanca_ramadan", "dst", "2026-02-15 02:30:00 Africa/Casablanca"),
    # historical rule changes
    ("tokyo_1948_gap", "history", "1948-05-02 00:30:00 Asia/Tokyo"),
    ("tokyo_1948_summer", "history", "1948-07-01 12:00:00 Asia/Tokyo"),
    ("tokyo_1950_summer", "history", "1950-07-01 12:00:00 Asia/Tokyo"),
    ("tokyo_1951_overlap", "history", "1951-09-08 00:30:00 Asia/Tokyo"),
    ("tokyo_1952_summer", "history", "1952-07-01 12:00:00 Asia/Tokyo"),
    ("tokyo_1887_lmt", "history", "1887-12-31 12:00:00 Asia/Tokyo"),
    ("moscow_2011_gap", "history", "2011-03-27 02:30:00 Europe/Moscow"),
    ("moscow_2012", "history", "2012-01-01 12:00:00 Europe/Moscow"),
    ("moscow_2014_overlap", "history", "2014-10-26 01:30:00 Europe/Moscow"),
    ("moscow_2015", "history", "2015-01-01 12:00:00 Europe/Moscow"),
    ("apia_skipped_day", "history", "2011-12-30 12:00:00 Pacific/Apia"),
    ("apia_before", "history", "2011-12-29 23:59:59 Pacific/Apia"),
    ("apia_after", "history", "2011-12-31 00:00:00 Pacific/Apia"),
    ("ny_1883_lmt", "history", "1883-11-18 11:00:00 America/New_York"),
    ("amsterdam_1937", "history", "1937-06-30 12:00:00 Europe/Amsterdam"),
    ("pyongyang_2016", "history", "2016-01-01 12:00:00 Asia/Pyongyang"),
    ("pyongyang_2019", "history", "2019-01-01 12:00:00 Asia/Pyongyang"),
    ("sao_paulo_2018_dst", "history", "2018-12-01 12:00:00 America/Sao_Paulo"),
    ("kolkata_1943", "history", "1943-01-01 12:00:00 Asia/Kolkata"),
    ("monrovia_1971", "history", "1971-06-01 12:00:00 Africa/Monrovia"),
    ("manila_1844", "history", "1844-12-31 12:00:00 Asia/Manila"),
    ("juneau_1867", "history", "1867-10-18 12:00:00 America/Juneau"),
    # far future: beyond the explicit transitions of a zoneinfo file
    ("ny_2040_summer", "future", "2040-07-01 12:00:00 America/New_York"),
    ("ny_2500_summer", "future", "2500-07-01 12:00:00 America/New_York"),
    ("ny_9999_summer", "future", "9999-07-01 12:00:00 America/New_York"),
    ("london_3000_gap", "future", "3000-03-30 01:30:00 Europe/London"),
    # names that do not exist, or exist only on some hosts
    ("no_tokio", "nonexistent", "2026-01-01 00:00:00 Asia/Tokio"),
    ("no_lowercase", "nonexistent", "2026-01-01 00:00:00 asia/tokyo"),
    ("no_uppercase", "nonexistent", "2026-01-01 00:00:00 ASIA/TOKYO"),
    ("no_jst", "nonexistent", "2026-01-01 00:00:00 JST"),
    ("no_region_only", "nonexistent", "2026-01-01 00:00:00 Asia/"),
    ("no_region", "nonexistent", "2026-01-01 00:00:00 Asia"),
    ("no_dotdot", "nonexistent", "2026-01-01 00:00:00 Asia/../Asia/Tokyo"),
    ("no_localtime", "nonexistent", "2026-01-01 00:00:00 localtime"),
    ("no_posixrules", "nonexistent", "2026-01-01 00:00:00 posixrules"),
    ("no_posix_dir", "nonexistent", "2026-01-01 00:00:00 posix/Asia/Tokyo"),
    ("no_right_dir", "nonexistent", "2026-01-01 00:00:00 right/Asia/Tokyo"),
    ("no_absolute", "nonexistent", "2026-01-01 00:00:00 /etc/localtime"),
    ("no_file_prefix", "nonexistent", "2026-01-01 00:00:00 file:Asia/Tokyo"),
    ("no_file_absolute", "nonexistent", "2026-01-01 00:00:00 file:/etc/localtime"),
    ("no_tab_file", "nonexistent", "2026-01-01 00:00:00 zone.tab"),
    ("no_libc_localtime", "nonexistent", "2026-01-01 00:00:00 libc:localtime"),
    ("no_libc_utc", "nonexistent", "2026-01-01 00:00:00 libc:UTC"),
    ("no_colon_localtime", "nonexistent", "2026-01-01 00:00:00 :localtime"),
    ("no_fixed_prefix", "nonexistent", "2026-01-01 00:00:00 Fixed/UTC+09:00:00"),
    ("no_trailing_blank", "nonexistent", "2026-01-01 00:00:00 Asia/Tokyo "),
    ("no_two_zones", "nonexistent", "2026-01-01 00:00:00 Asia/Tokyo UTC"),
    ("old_est", "nonexistent", "2026-01-01 00:00:00 EST"),
    ("old_est5edt", "nonexistent", "2026-07-01 00:00:00 EST5EDT"),
    ("old_pst8pdt", "nonexistent", "2026-07-01 00:00:00 PST8PDT"),
    ("old_factory", "nonexistent", "2026-01-01 00:00:00 Factory"),
    ("posix_tz_string", "nonexistent", "2026-07-01 00:00:00 JST-9"),
    # date boundaries and limits of the TIMESTAMP range
    ("end_of_year", "boundary", "2026-12-31 23:59:59.999999 Asia/Tokyo"),
    ("leap_day", "boundary", "2024-02-29 12:00:00 Asia/Tokyo"),
    ("no_leap_day", "boundary", "2026-02-29 12:00:00 Asia/Tokyo"),
    ("leap_day_2000", "boundary", "2000-02-29 23:59:59.999999 America/New_York"),
    ("no_leap_day_1900", "boundary", "1900-02-29 00:00:00 Europe/London"),
    ("min_utc", "boundary", "0001-01-01 00:00:00 UTC"),
    ("max_utc", "boundary", "9999-12-31 23:59:59.999999 UTC"),
    ("min_tokyo", "boundary", "0001-01-01 00:00:00 Asia/Tokyo"),
    ("min_tokyo_inside", "boundary", "0001-01-01 09:18:59 Asia/Tokyo"),
    ("min_tokyo_lmt_edge", "boundary", "0001-01-01 09:19:00 Asia/Tokyo"),
    ("max_tokyo", "boundary", "9999-12-31 23:59:59.999999 Asia/Tokyo"),
    ("min_la", "boundary", "0001-01-01 00:00:00 America/Los_Angeles"),
    ("max_la", "boundary", "9999-12-31 23:59:59.999999 America/Los_Angeles"),
    ("max_la_inside", "boundary", "9999-12-31 15:59:59.999999 America/Los_Angeles"),
    ("min_plus9", "boundary", "0001-01-01 00:00:00+09:00"),
    ("max_minus1", "boundary", "9999-12-31 23:59:59.999999-01:00"),
    ("year_zero", "boundary", "0000-12-31 23:59:59 UTC"),
    ("year_10000", "boundary", "10000-01-01 00:00:00 UTC"),
    ("leap_second", "boundary", "2016-12-31 23:59:60 UTC"),
    ("hour_24", "boundary", "2026-01-01 24:00:00 Asia/Tokyo"),
    ("epoch_tokyo", "boundary", "1970-01-01 09:00:00 Asia/Tokyo"),
    ("before_epoch", "boundary", "1969-12-31 23:59:59.999999 Asia/Tokyo"),
    ("y2038", "boundary", "2038-01-19 03:14:08 UTC"),
    ("midnight_tokyo_is_previous_day", "boundary", "2026-03-01 00:00:00 Asia/Tokyo"),
    # fixed offsets
    ("off_plus0900", "offset", "2026-01-01 00:00:00+09:00"),
    ("off_plus09", "offset", "2026-01-01 00:00:00+09"),
    ("off_minus08", "offset", "2026-01-01 00:00:00-08"),
    ("off_utc_plus9", "offset", "2026-01-01 00:00:00 UTC+9"),
    ("off_utc_minus0330", "offset", "2026-01-01 00:00:00 UTC-03:30"),
    ("off_plus14", "offset", "2026-01-01 00:00:00+14:00"),
    ("off_plus1401", "offset", "2026-01-01 00:00:00+14:01"),
    ("off_minus12", "offset", "2026-01-01 00:00:00-12:00"),
    ("off_z", "offset", "2026-01-01 00:00:00Z"),
    ("off_blank_z", "offset", "2026-01-01 00:00:00 Z"),
    ("off_t_separator", "offset", "2026-01-01T00:00:00+09:00"),
    ("off_etc_gmt_plus9", "offset", "2026-01-01 00:00:00 Etc/GMT+9"),
    ("off_etc_gmt_minus14", "offset", "2026-01-01 00:00:00 Etc/GMT-14"),
    ("off_etc_gmt_minus15", "offset", "2026-01-01 00:00:00 Etc/GMT-15"),
    # UTC and its names
    ("utc", "utc", "2026-01-01 00:00:00 UTC"),
    ("etc_utc", "utc", "2026-01-01 00:00:00 Etc/UTC"),
    ("gmt", "utc", "2026-01-01 00:00:00 GMT"),
    ("etc_gmt", "utc", "2026-01-01 00:00:00 Etc/GMT"),
    ("gmt0", "utc", "2026-01-01 00:00:00 GMT0"),
    ("zulu", "utc", "2026-01-01 00:00:00 Zulu"),
    ("uct", "utc", "2026-01-01 00:00:00 UCT"),
    ("universal", "utc", "2026-01-01 00:00:00 Universal"),
    ("etc_unknown", "utc", "2026-01-01 00:00:00 Etc/Unknown"),
    ("utc_lowercase", "utc", "2026-01-01 00:00:00 utc"),
    # links and old names
    ("calcutta", "link", "2026-01-01 00:00:00 Asia/Calcutta"),
    ("kolkata", "link", "2026-01-01 00:00:00 Asia/Kolkata"),
    ("katmandu", "link", "2026-01-01 00:00:00 Asia/Katmandu"),
    ("us_pacific", "link", "2026-07-01 00:00:00 US/Pacific"),
    ("japan", "link", "2026-01-01 00:00:00 Japan"),
    ("saigon", "link", "2026-01-01 00:00:00 Asia/Saigon"),
    ("kiev", "link", "2026-07-01 00:00:00 Europe/Kiev"),
    ("kyiv", "link", "2026-07-01 00:00:00 Europe/Kyiv"),
    ("buenos_aires", "link", "2026-01-01 00:00:00 America/Buenos_Aires"),
    ("rangoon", "link", "2026-01-01 00:00:00 Asia/Rangoon"),
    ("gb", "link", "2026-07-01 00:00:00 GB"),
    ("prc", "link", "2026-01-01 00:00:00 PRC"),
    ("godthab", "link", "2026-07-01 00:00:00 America/Godthab"),
    ("nuuk", "link", "2026-07-01 00:00:00 America/Nuuk"),
    ("ciudad_juarez", "link", "2026-07-01 00:00:00 America/Ciudad_Juarez"),
    ("coyhaique", "link", "2026-07-01 00:00:00 America/Coyhaique"),
    # no zone at all: the default time zone of the request decides
    ("default_plain", "default", "2026-01-01 00:00:00"),
    ("default_ny_gap_time", "default", "2026-03-08 02:30:00"),
    ("default_tokyo_1948_gap_time", "default", "1948-05-02 00:30:00"),
    ("default_min", "default", "0001-01-01 00:00:00"),
    ("default_max", "default", "9999-12-31 23:59:59.999999"),
    ("default_date_only", "default", "2026-01-01"),
]

SHAPES = [
    ("lit", "SELECT TIMESTAMP '%s'"),
    ("cast", "SELECT CAST('%s' AS TIMESTAMP)"),
    ("safe", "SELECT SAFE_CAST('%s' AS TIMESTAMP)"),
    ("nest", "SELECT CAST(SAFE_CAST('%s' AS TIMESTAMP) AS STRING)"),
    ("cmp", "SELECT ordered_at < '%s' FROM raw.orders"),
]

# statements whose folding uses the default time zone without a zone text in a literal
EXTRA = [
    ("x_date_to_ts", "default", "SELECT CAST(DATE '2026-03-08' AS TIMESTAMP)"),
    ("x_datetime_to_ts_gap", "default", "SELECT CAST(DATETIME '2026-03-08 02:30:00' AS TIMESTAMP)"),
    ("x_datetime_to_ts_1948", "default", "SELECT CAST(DATETIME '1948-05-02 00:30:00' AS TIMESTAMP)"),
    ("x_ts_to_string", "default", "SELECT CAST(TIMESTAMP '2026-01-01 00:00:00+00' AS STRING)"),
    ("x_ts_to_string_1948", "default", "SELECT CAST(TIMESTAMP '1948-06-30 15:00:00+00' AS STRING)"),
    ("x_ts_to_date", "default", "SELECT CAST(TIMESTAMP '2026-01-01 20:00:00+00' AS DATE)"),
    ("x_ts_to_datetime", "default", "SELECT CAST(TIMESTAMP '2026-01-01 20:00:00+00' AS DATETIME)"),
    ("x_ts_to_time", "default", "SELECT CAST(TIMESTAMP '2026-01-01 20:00:00+00' AS TIME)"),
    ("x_string_to_date_via_ts", "default", "SELECT CAST(CAST('2026-01-01 00:30:00 America/New_York' AS TIMESTAMP) AS DATE)"),
    ("x_range_ts", "default", "SELECT RANGE<TIMESTAMP> '[2026-01-01 00:00:00 Asia/Tokyo, 2026-03-08 02:30:00 America/New_York)'"),
    ("x_range_ts_no_zone", "default", "SELECT RANGE<TIMESTAMP> '[2026-01-01 00:00:00, 2026-01-02 00:00:00)'"),
    ("x_array_safe", "default", "SELECT [SAFE_CAST('2026-11-01 01:30:00 America/New_York' AS TIMESTAMP), SAFE_CAST('2026-01-01 00:00:00 Asia/Tokio' AS TIMESTAMP)]"),
    ("x_insert_values", "default", "INSERT INTO raw.orders (order_id, customer_id, ordered_at) VALUES (1, 2, '2011-12-30 12:00:00 Pacific/Apia')"),
    ("x_where_between", "default", "SELECT order_id FROM raw.orders WHERE ordered_at BETWEEN '2026-03-08 02:30:00 America/New_York' AND '2026-11-01 01:30:00 America/New_York'"),
    ("x_in_list", "default", "SELECT order_id FROM raw.orders WHERE ordered_at IN ('2026-01-01 00:00:00 Asia/Calcutta', '2026-01-01 00:00:00 Europe/Kiev')"),
    ("x_coalesce_safe", "default", "SELECT COALESCE(SAFE_CAST('1951-09-08 00:30:00 Asia/Tokyo' AS TIMESTAMP), ordered_at) FROM raw.orders"),
    ("x_function_zone_arg", "default", "SELECT TIMESTAMP('2026-01-01 00:00:00', 'Asia/Tokyo'), STRING(TIMESTAMP '2026-01-01 00:00:00+00', 'Asia/Tokio')"),
    ("x_at_time_zone", "default", "SELECT CAST(ordered_at AS STRING AT TIME ZONE 'Asia/Tokio') FROM raw.orders"),
    ("x_current_timestamp", "default", "SELECT CURRENT_TIMESTAMP(), CURRENT_DATE(), CURRENT_DATE('Asia/Tokyo')"),
    ("x_extract_zone", "default", "SELECT EXTRACT(HOUR FROM TIMESTAMP '2026-01-01 00:00:00+00' AT TIME ZONE 'Asia/Tokyo')"),
]


def main(out):
    os.makedirs(out, exist_ok=True)
    cases = []
    n = 0
    for mid, category, text in MOMENTS:
        for sid, shape in SHAPES:
            n += 1
            name = "z%03d_%s_%s" % (n, mid, sid)
            cases.append({"id": name, "category": category, "moment": text, "shape": sid, "sql": shape % text})
    for xid, category, sql in EXTRA:
        n += 1
        cases.append({"id": "z%03d_%s" % (n, xid), "category": category, "moment": None, "shape": "extra", "sql": sql})
    with open(os.path.join(out, "cases.json"), "w", encoding="utf-8", newline="\n") as f:
        json.dump(cases, f, indent=1, ensure_ascii=False)
        f.write("\n")
    print("cases: %d (%d moments x %d shapes + %d)" % (len(cases), len(MOMENTS), len(SHAPES), len(EXTRA)))


if __name__ == "__main__":
    main(sys.argv[1])
