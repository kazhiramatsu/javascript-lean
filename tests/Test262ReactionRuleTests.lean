import Test262AsyncHeadRules
import Test262AsyncNullRules

/- The two iterator clients each supply their own handler relation. -/

#print axioms JsProof.Test262.AsyncHead.Commands
#print axioms JsProof.Test262.AsyncHead.Request
#print axioms JsProof.Test262.AsyncHead.Reaction
#print axioms JsProof.Test262.AsyncHead.rules
#print axioms JsProof.Test262.AsyncHead.reaction_sound
#print axioms JsProof.Test262.AsyncHead.Reaction.execute
#print axioms JsProof.Test262.AsyncHead.implements
#print axioms JsProof.Test262.AsyncHead.Interpreted
#print axioms JsProof.Test262.AsyncHead.interpreted_iff

#print axioms JsProof.Test262.AsyncNull.Commands
#print axioms JsProof.Test262.AsyncNull.Reaction
#print axioms JsProof.Test262.AsyncNull.rules
#print axioms JsProof.Test262.AsyncNull.reaction_sound
#print axioms JsProof.Test262.AsyncNull.Reaction.execute
#print axioms JsProof.Test262.AsyncNull.implements
#print axioms JsProof.Test262.AsyncNull.Interpreted
#print axioms JsProof.Test262.AsyncNull.interpreted_iff
