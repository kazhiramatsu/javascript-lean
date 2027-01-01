import JSequence
namespace JsProof.JSCert.Typed.Execution
open Concrete
section
variable (cfg : Input) (need : Needs) (s t : State) (c : Context)
    (body : Stmt) (o other : Outcome) (req : Request .t_number)
    (h : Open cfg need (.stat s c body o)) (p : need (.stat s c body o))
    (d : Reply .t_descriptor)

-- A suspended statement cannot change its inputs, output or proof policy.
#check_failure (show Open cfg need (.stat t c body o) from h)
#check_failure (show Open cfg need (.stat s c body other) from h)
#check_failure (show Open cfg (fun _ => False) (.stat s c body o) from Open.hole p)
#check_failure (show Derives cfg (.stat s c body o) from h)
#check_failure Judgment.spec s c req d
end

end JsProof.JSCert.Typed.Execution
