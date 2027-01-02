import JSourceCallReaderExecution

/-! Negative controls. Rejection concerns this reader. Some controls are
valid programs outside the profile and are not JavaScript syntax errors. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallReader

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Control Local
open CallTree (Tree Code)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s src left right : String} {ts rest : Tokens} {q r : Code} {p : Pipe.Package}
  {plan : Surface} {args : List Surface} {fuel : Nat} {cmds : List Param.Command}
variable {cfg : Input} {st post other : St} {cx : Ctx} {n i : Nat}
  {e f : E .t_expr} {x y : Flow.Val} {out : Out}

theorem rejected (bad : read s = none) : compile s = none ∧
    ∀ cfg st cx out, ¬Executes cfg st cx s out := by
  have absent : compile s = none := by rw [compile,bad]; rfl
  exact ⟨absent,fun _ _ _ _ ⟨e,ok,_⟩ => by rw [absent] at ok; cases ok⟩

theorem no_input : read "" = none := by kernel_rfl

theorem no_directive :
    read "(function(x){return x;})(this)" = none := by kernel_rfl

theorem escaped :
    read "(function(x){'use\\x20strict';return x;})(this)" = none := by kernel_rfl

theorem parenthesized :
    read "(function(x){('use strict');return x;})(this)" = none := by kernel_rfl

theorem bytes_after_quote :
    read "(function(x){'use strict' + '';return x;})(this)" = none := by kernel_rfl

theorem comment :
    read "(function(x){'use strict';return/*same line*/x;})(this)" = none := by kernel_rfl

theorem joined_return :
    read "(function(x){'use strict';returnx;})(this)" = none := by kernel_rfl

theorem joined_arg :
    read "(function(x){'use strict';return x;})(thisthis)" = none := by kernel_rfl

theorem newline :
    read "(function(x){'use strict';return\nx;})(this)" = none := by kernel_rfl

theorem carriage_return :
    read "(function(x){'use strict';return \r\n x;})(this)" = none := by kernel_rfl

theorem unicode_break :
    read "(function(x){'use strict';return\u2028x;})(this)" = none := by kernel_rfl

theorem wrong_parameter :
    read "(function(y){'use strict';return x;})(this)" = none := by kernel_rfl

theorem duplicate :
    read "(function(x,x){'use strict';return x;})(this)" = none := by kernel_rfl

theorem wrong_write :
    read "(function(x){'use strict';y=true;return x;})(this)" = none := by kernel_rfl

theorem spinner :
    read "(function(x){'use strict';for(;x;x=true){} return x;})(this)" = none := by kernel_rfl

theorem trailing_comma :
    read "(function(x){'use strict';return x;})(this,)" = none := by kernel_rfl

theorem elision :
    read "(function(x){'use strict';return x;})(,this)" = none := by kernel_rfl

theorem misplaced :
    read "(function(x){'use strict';return x;}(this))" = none := by kernel_rfl

theorem bad_unused :
    read "(function(x){'use strict';return x;})(this,(function(x){return x;})())" = none :=
  by kernel_rfl

theorem unclosed :
    read "(function(x){'use strict';return x;})(this" = none := by kernel_rfl

theorem extra_token :
    read "(function(x){'use strict';return x;})(this))" = none := by kernel_rfl

theorem second_expression :
    read "(function(x){'use strict';return x;})(this);this" = none := by kernel_rfl

theorem comma_operator :
    read "this,(function(x){'use strict';return x;})()" = none := by kernel_rfl

theorem trailing_line :
    read "(function(x){'use strict';return x;})(this)\nthis" = none := by kernel_rfl

theorem too_large (big : 4096 < s.utf8ByteSize) :
    compile s = none ∧ ∀ cfg st cx out, ¬Executes cfg st cx s out :=
  rejected (rejects_oversize big)

end JsProof.JSCert.Source.CallReader

#print axioms JsProof.JSCert.Source.CallReader.rejected
#print axioms JsProof.JSCert.Source.CallReader.no_input
#print axioms JsProof.JSCert.Source.CallReader.no_directive
#print axioms JsProof.JSCert.Source.CallReader.escaped
#print axioms JsProof.JSCert.Source.CallReader.parenthesized
#print axioms JsProof.JSCert.Source.CallReader.bytes_after_quote
#print axioms JsProof.JSCert.Source.CallReader.comment
#print axioms JsProof.JSCert.Source.CallReader.joined_return
#print axioms JsProof.JSCert.Source.CallReader.joined_arg
#print axioms JsProof.JSCert.Source.CallReader.newline
#print axioms JsProof.JSCert.Source.CallReader.carriage_return
#print axioms JsProof.JSCert.Source.CallReader.unicode_break
#print axioms JsProof.JSCert.Source.CallReader.wrong_parameter
#print axioms JsProof.JSCert.Source.CallReader.duplicate
#print axioms JsProof.JSCert.Source.CallReader.wrong_write
#print axioms JsProof.JSCert.Source.CallReader.spinner
#print axioms JsProof.JSCert.Source.CallReader.trailing_comma
#print axioms JsProof.JSCert.Source.CallReader.elision
#print axioms JsProof.JSCert.Source.CallReader.misplaced
#print axioms JsProof.JSCert.Source.CallReader.bad_unused
#print axioms JsProof.JSCert.Source.CallReader.unclosed
#print axioms JsProof.JSCert.Source.CallReader.extra_token
#print axioms JsProof.JSCert.Source.CallReader.second_expression
#print axioms JsProof.JSCert.Source.CallReader.comma_operator
#print axioms JsProof.JSCert.Source.CallReader.trailing_line
#print axioms JsProof.JSCert.Source.CallReader.too_large
