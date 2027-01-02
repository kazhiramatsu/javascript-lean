import JModelNumberRequest

/-!
Compile the individual statements. A failed assertion blocks the trace.
An expected range exception is caught at the call and changes no
bindings beyond the effects already produced by the call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.NumberMethod
open Test262 Test262.NumberFormat Values
open ObjectBox (World State Brand put)
open GeneratorMeta (V key flag num)
open AssignmentProperty (Layout)
open Flow (Runs)
open Flow.Linear (Code machine fetch fetching insisting require require_iff)
variable {h t u z : World} {self param : V} {x : Option Number} {m : Method}
  {out : Reply} {converted : ConvertedValue} {arg : Argument} {req : Request}
  {cls : Option Layout} {cmd : NumberFormat.Command} {xs ys cs : List NumberFormat.Command}
variable {check : NumberFormat.Check} {v : V} {own : Bool}

def assertLength (own : Bool) (v : V) : Code World Unit :=
  (BoxMethod.load Brand.number.prototype (key "toFixed") (.object Brand.number.prototype)
    (.object Method.toFixed.id)).bind fun _ =>
  if own then .read fun s => fetch (s.node Method.toFixed.id) fun o =>
    require (v = flag (o.own Objects.Assign.lengthKey).isSome) (.done ())
  else BoxMethod.load Method.toFixed.id Objects.Assign.lengthKey (.object Method.toFixed.id) v

theorem length_iff :
    Runs machine (assertLength own v) h () t ↔ Observed h own v ∧ t = h := by
  rw [assertLength,BoxMethod.picked,Observed,and_assoc]
  apply and_congr Iff.rfl
  cases own with
  | false => exact BoxMethod.loaded.trans (and_congr Iff.rfl eq_comm)
  | true =>
    rw [ite_eq_left rfl,Runs.read_iff,fetching,ite_eq_left rfl]
    constructor
    · rintro ⟨o,node,rest⟩
      obtain ⟨same,done⟩ := require_iff.mp rest
      exact ⟨⟨o,node,same⟩,(Runs.done_iff.mp done).2.symm⟩
    · rintro ⟨⟨o,node,same⟩,rfl⟩
      exact ⟨o,node,require_iff.mpr ⟨same,.done⟩⟩

def statement (cls : Option Layout) : NumberFormat.Command → Code World Unit
  | .test r check => (perform hooks r).bind fun out =>
    Flow.Linear.insist (matchesCheck check out) (.done ())
  | .init name item => (evaluate item).bind fun v => .read fun s => .write (put s name v) (.done ())
  | .derived n => fetch cls fun c => .read fun s =>
    fetch (ClassBoxed.create .number c s "n" [.primitive (.number n)]) fun after =>
    .write after (.done ())
  | .alias m => (BoxMethod.load Brand.number.prototype (key m.label) (.object Brand.number.prototype)
      (.object m.id)).bind fun _ => .read fun s => .write (put s m.label (.object m.id)) (.done ())
  | .reset => .read fun s => fetch (ObjectBox.lookup s "calls") fun _ =>
    .write (put s "calls" (num 0)) (.done ())
  | .count n => .read fun s =>
    require (ObjectBox.lookup s "calls" = some (.primitive (.number n))) (.done ())
  | .ownLength present => assertLength true (flag present)
  | .length n => assertLength false (.primitive (.number n))

theorem step_iff : Runs machine (statement cls cmd) h () t ↔ Step cls h t cmd := by
  cases cmd with
  | test =>
    rw [statement,Runs.bind_iff,Step]
    constructor
    · rintro ⟨_,_,one,more⟩
      obtain ⟨ok,done⟩ := insisting.mp more
      obtain ⟨_,rfl⟩ := Runs.done_iff.mp done
      exact ⟨_,(perform_iff hooks_ok).mp one,matches_iff.mp ok⟩
    · rintro ⟨_,one,ok⟩
      exact ⟨_,_,(perform_iff hooks_ok).mpr one,insisting.mpr ⟨matches_iff.mpr ok,.done⟩⟩
  | init =>
    rw [statement,Runs.bind_iff,Step]
    apply exists_congr; intro v
    apply exists_congr; intro s
    rw [evaluated,Runs.read_iff,Runs.write_iff,Runs.done_iff,and_iff_right rfl]
    exact and_congr Iff.rfl eq_comm
  | derived =>
    rw [statement,fetching,Step]
    constructor
    · rintro ⟨c,hit,more⟩
      rw [Runs.read_iff,fetching] at more
      obtain ⟨_,created,last⟩ := more
      obtain ⟨_,rfl⟩ := Runs.done_iff.mp (Runs.write_iff.mp last)
      exact ⟨c,hit,ClassBoxed.create_iff.mp created⟩
    · rintro ⟨c,hit,created⟩
      exact ⟨c,hit,.read (fetching.mpr ⟨_,ClassBoxed.create_iff.mpr created,.write .done⟩)⟩
  | alias =>
    rw [statement,BoxMethod.picked,Runs.read_iff,Runs.write_iff,Runs.done_iff,and_iff_right rfl,Step]
    exact and_congr Iff.rfl eq_comm
  | reset =>
    rw [statement,Runs.read_iff,fetching,Step]
    apply exists_congr; intro old
    rw [Runs.write_iff,Runs.done_iff,and_iff_right rfl]
    exact and_congr Iff.rfl eq_comm
  | count =>
    rw [statement,Runs.read_iff,require_iff,Runs.done_iff,and_iff_right rfl,Step]
    exact and_congr Iff.rfl eq_comm
  | length | ownLength => exact length_iff

end JsProof.JSCert.Registered.NumberMethod
