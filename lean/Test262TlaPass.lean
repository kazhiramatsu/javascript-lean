import Test262TlaDelivery
import Test262TlaRead

/-!
A successful Module-goal source reaches normal body completion, settles
its execution capability, and delivers the corresponding reaction to
an empty queue with no outstanding unhandled rejections.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleAwait
open Objects

structure Success (p : Program) (start before : World) (last : Clock) : Prop where
  hasAwait : p.awaits = true
  declared : Modules.admissible p.record = true
  prepared : instantiate (p.collect {}) = some start
  evaluated : ∃ v, run p start = some (.fulfilled v,before)
  observed : Completed before.clock normal last

theorem Success.finished {p start before last} (done : Success p start before last) :
    clean last ∧ last.reverse = (.moduleDone,normal)::before.clock.reverse := by
  obtain ⟨_,_,delivery⟩ := done.observed.delivered
  exact ⟨done.observed.clean,delivery.recorded⟩

theorem success {p} (ok : check p = true) :
    ∃ start before last, Success p start before last := by
  have ran : ∃ w, execute p = some (normal,w) := by
    unfold check at ok
    cases h : execute p with
    | none => rw [h] at ok; contradiction
    | some pair =>
      obtain ⟨r,w⟩ := pair
      rw [h] at ok
      cases r with
      | rejected _ => contradiction
      | fulfilled v =>
        cases v with
        | scalar d => cases d <;> first | exact ⟨_,rfl⟩ | contradiction
        | _ => contradiction
  obtain ⟨w,ran⟩ := ran
  unfold execute at ran
  obtain ⟨_,guarded,ran⟩ := Assign.bind_some_iff.mp ran
  have valid : p.valid = true := by
    cases h : p.valid with
    | false => rw [h] at guarded; contradiction
    | true => rfl
  obtain ⟨hasAwait,declared⟩ := (Bool.and_eq_true _ _).mp valid
  obtain ⟨start,prepared,ran⟩ := Assign.bind_some_iff.mp ran
  obtain ⟨⟨r,before⟩,evaluated,ran⟩ := Assign.bind_some_iff.mp ran
  obtain ⟨⟨out,last⟩,delivered,eq⟩ := Assign.bind_some_iff.mp ran
  change some (out,{before with clock := last}) = some (normal,w) at eq
  have same := congrArg Prod.fst (Option.some.inj eq)
  change out = normal at same
  subst out
  obtain ⟨result,done⟩ := completed delivered
  cases r with
  | rejected _ => contradiction
  | fulfilled v =>
    exact ⟨start,before,last,hasAwait,declared,prepared,⟨v,evaluated⟩,done⟩

def Pass (source : String) : Prop :=
  ∃ header body ts p start before last,
    source = header ++ body ∧ headerOK header = true ∧ lexAll body = .ok ts ∧
    parse ts = some p ∧ Success p start before last ∧ clean last ∧
    last.reverse = (.moduleDone,normal)::before.clock.reverse

theorem pass {source header body : String} {ts : Tokens} {p : Program}
    (bind : source = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p) (evaluation : check p = true) :
    Pass source := by
  obtain ⟨start,before,last,ok⟩ := success evaluation
  exact ⟨header,body,ts,p,start,before,last,bind,comment,lex,parsed,ok,ok.finished⟩

end JsProof.Test262.ModuleAwait
