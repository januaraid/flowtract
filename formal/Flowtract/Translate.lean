import Flowtract.Translate.Step
import Flowtract.Translate.StepSound
import Flowtract.Translate.Faithful
import Flowtract.Translate.Sends
import Flowtract.Translate.Variables
import Flowtract.Translate.Refusal
import Flowtract.Translate.Noted
import Flowtract.Translate.Followed
import Flowtract.Translate.Branches
import Flowtract.Translate.KeptNames

/-!
# Flowtract.Translate — the operation `translate`

From the compiled SQL of a run to the formal model that the verification uses.

| part | module |
|---|---|
| what the shell hands over; the judgement before a statement is read | `Phases` |
| the judgement as a whole, `step`: what the executable runs | `Step` |
| the declarations made of the contracts, and the request to the analyzer | `Declare`, `Contracts` |
| the result, `Delivered`, and how it is written | `Delivered`, `Document`, `Render` |
| what is proved of a delivered translation | `StepSound`, `Faithful`, `Noted` |
| what is proved of a refusal | `Refusal` |
| how many names the checks of views keep | `KeptNames` |
-/
