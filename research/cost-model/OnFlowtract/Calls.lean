import Cost.Reach
import Flowtract.Translate.Step

/-!
# Who puts the views in the place of their names

`OnFlowtract.Unfolded` shows what a walk through the result of `Views.plan` costs. These are the functions of the
translation that call it. A new one stops the build here, and whoever adds it looks whether it walks through the
result. This bounds nothing: that the functions in the list do not walk through it is not shown.
-/

open Flowtract.GoogleSql Flowtract.Translate

#calls Flowtract.Translate.step : Core.Views.plan from [Core.Stages.typedBy, Core.Closure.typedBy, Core.Stages.typed, Core.Closure.typed,
  Tree.stagesBy, Tree.nodesBy, Tree.stagesConv, Tree.nodesConv, cachedFaults, shown, readIn, momentsIn, momentsOf]

-- `Views.plan` is small enough to be put in place by the compiler; `Rel.inline` calls itself and never is.
#calls Flowtract.Translate.step : Core.Rel.inline from [Core.Views.plan]
