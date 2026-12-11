import LawDiff.Diff.Render

namespace LawDiff.Cases.TransitionalBenefit

open LawDiff.Core LawDiff.Diff

private def fieldName : Fin 4 → String
  | 0 => "y"
  | 1 => "p"
  | 2 => "a"
  | 3 => "t"

def rowText (q : ReportEntry 4) : String := reportRowText fieldName q

end LawDiff.Cases.TransitionalBenefit
