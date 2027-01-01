import FlowClassPowerExpression

/-! Compute each member on a private object before publishing the layout.
    Accessor pairs evaluate two keys and read back the first descriptor
    before installing the setter. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedPower.PowerFlow
open Values (Number Text Datum)
open Objects (Object Descriptor Key)
open Flow (Runs)
open Flow.OrdinaryAccess
open Flow.Effect (Implements)

def install (m : Member) (st : Bool) (e : Expr) (base : Object) : Code Object :=
  (key e false).bind fun k =>
  match m with
  | .pair .. =>
    let desc := Descriptor.accessor (some (code st false)) none false true
    (.done (base.put k desc) : Code Object).bind fun first =>
    (key e false).bind fun k' =>
    (.done (first.own k') : Code (Option Descriptor)).bind fun
      | some (.accessor getter _ en conf) =>
          .done (first.put k' (.accessor getter (some (code st true)) en conf))
      | _ => .done first
  | _ => .done (base.put k (m.description st))

theorem install_run (l ops m st e base h) :
    Runs (machine l ops) (install m st e base) h (m.install st base (e.key ops)) h := by
  rw [install,known (key_name ..)]
  cases m with
  | pair _ _ =>
    rw [known (.done ..),known (key_name ..),known (.done ..)]
    unfold Member.install
    dsimp only
    cases (base.put (e.key ops)
      (.accessor (some (code st false)) none false true)).own (e.key ops) with
    | none => exact .done ..
    | some d => cases d <;> exact .done ..
  | _ => exact .done ..

def prepare (m : Option Member) (e : Expr) : Code Object :=
  match m with
  | none => .done {}
  | some member => install member true e {}

def construct (l : Layout) (e : Expr) : Code Unit :=
  let proto : Object := {}
  let obj : Object := {prototype := if l.staticMember.isSome then some 1 else none}
  let m := l.instanceMember
  (install m false e (if m.inherited then proto else obj)).bind fun owned =>
  (prepare l.staticMember e).bind fun cls =>
  let instanceObj := if m.inherited then obj else owned
  let base := if m.inherited then owned else proto
  .write {nodes := [instanceObj,base,cls], extra := ()} (.done ())

def empty : Store := ⟨[],()⟩

theorem initialized_run (l ops e) :
    Runs (machine l ops) (construct l e) empty () (initialized l (e.key ops)) := by
  rw [construct,known (install_run ..)]
  unfold initialized
  dsimp only
  cases l.instanceMember.inherited <;> cases l.staticMember with
  | none => exact Runs.bind_iff.mpr ⟨_,_,.done ..,.write (.done ..)⟩
  | some member => exact Runs.bind_iff.mpr ⟨_,_,install_run ..,.write (.done ..)⟩

end JsProof.Test262.ComputedPower.PowerFlow
