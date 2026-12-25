import OnFlowtract.Splits
import Flowtract.Reading.Ja

/-! The rule of the product whose search `OnFlowtract.branches_two` bounds. -/

namespace OnFlowtract
open Flowtract.Reading

-- Checked by running, not by proof: the kernel takes half a minute to read the rules from their texts.
#guard (Ja.rules.find? (·.id == "moreBranches")).map (·.holes) == some [(.branch, ['／']), (.branches, [])]

end OnFlowtract
