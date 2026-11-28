import Section8.Proof

namespace Erdos132

/-- Section 8 of the large-n proof, conditional on the documented earlier results. -/
theorem section8 (hypotheses : EarlierSections) : False :=
  proveSection8 hypotheses

example : Section8Claim := section8

#print axioms Erdos132.section8

end Erdos132
