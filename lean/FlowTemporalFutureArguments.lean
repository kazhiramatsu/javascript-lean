import FlowTemporalFutureCells
import FlowTemporalCalendarArgument

/-!
The calendar is either an annotation, a bare identifier, a positional
argument or an own property of a fresh object. Build the argument
vector before entering a receiver method or converting its operands.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFutureComposition
open Objects Objects.Temporal TemporalFuture
open TemporalInvalid (Realm Ready)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open TemporalConstruct (Input Literal)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff bind_iff
  checkAt checkAt_iff path path_iff binding binding_iff)
open TemporalInvalidComposition (test_step)
open Flow (Runs)
variable {S : Type} {w t u z h : World S} {r : Realm} {p : TemporalFuture.Program}
  {strict : Bool} {sys : Machine S} {i j k n m : Nat} {global : Object}
  {x : Text} {args : List V} {f : Family} {v : Payload} {env : CalendarId.Host}
variable {trial : Trial} {item : Argument} {first : Bool} {op : Op}
   {l d : List Literal} {field : Bool} {trials : List Trial} {xs : List Text}


open TemporalCalendarComposition (arg arg_iff)

def arguments (r : Realm) (x : Text) : Argument → Code S (List V)
  | .name => .done [text x]
  | .annotation z => .done [text (stamp z x)]
  | .fields fields => (arg r (text x) (some ⟨fields,false⟩)).bind fun v => .done [v]
  | .position l d => .done (literals l ++ text x :: literals d)

theorem arguments_iff : Runs sys (arguments r x item) w args t ↔ Arguments r x w item args t := by
  constructor
  · intro run
    cases item with
    | name => cases run; exact .name
    | annotation => cases run; exact .annotation
    | position => cases run; exact .position
    | fields =>
      obtain ⟨_,_,created,done⟩ := Runs.bind_iff.mp run
      cases done
      exact .fields (arg_iff.mp created)
  · intro proof
    cases proof with
    | name | annotation | position => exact .done
    | fields created => exact Runs.bind (arg_iff.mpr created) .done

def bags : Argument → Nat
  | .fields _ => 1
  | _ => 0

theorem arguments_growth (h : Arguments r x w item args t) : Growth w t (bags item) 0 := by
  cases h with
  | name | annotation | position => exact unchanged _
  | fields made =>
    cases made
    exact push _ _ _

end JsProof.Test262.TemporalFutureComposition
