import Test262UnmappedState

/-! A call begins with the evaluated actual arguments and a distinct
list of initialized bindings. Successful observations require the full
chain of statement transitions, including in sloppy mode. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.UnmappedScripts
open DescriptorScripts

open Objects
variable {p : Call} {m last : ArgumentScripts.Frame} {strict : Bool}

def Entered (p : Call) (m : ArgumentScripts.Frame) : Prop :=
  ∃ x init i h, scalarValue p.head = some x ∧ prepare p.tail = some init ∧
    actuals init.heap (x :: init.extra) = some (.normal (.object i),h) ∧
    m = build p x init h i

theorem start_iff : start p = some m ↔ Entered p m := by
  unfold start Entered
  constructor
  · intro ok
    obtain ⟨x,value,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨init,prepared,rest⟩ := Assign.bind_some_iff.mp more
    obtain ⟨⟨result,h⟩,created,done⟩ := Assign.bind_some_iff.mp rest
    cases result with
    | normal v =>
      cases v with
      | object i => cases done; exact ⟨x,init,i,h,value,prepared,created,rfl⟩
      | _ => cases done
    | _ => cases done
  · rintro ⟨x,init,i,h,value,prepared,created,rfl⟩
    exact Assign.bind_some_iff.mpr ⟨x,value,Assign.bind_some_iff.mpr ⟨init,prepared,
      Assign.bind_some_iff.mpr ⟨_,created,rfl⟩⟩⟩

theorem Entered.unmapped (entry : Entered p m) : m.links = [] := by
  obtain ⟨x,init,i,h,_,_,_,rfl⟩ := entry
  rfl

theorem no_aliases (entry : Entered p m)
    (steps : ArgumentScripts.Steps strict false m p.code last) : last.links = [] := by
  cases eq : last.links with
  | nil => rfl
  | cons l ls =>
    have no := steps.no_relink (l := l) (by rw [entry.unmapped]; intro mem; cases mem)
    rw [eq] at no
    exact False.elim (no (.head _))

def Returns (strict : Bool) (p : Call) : Prop :=
  ∃ entry final v expected, Entered p entry ∧
    ArgumentScripts.Steps strict false entry p.code final ∧
    DescriptorScripts.lookup final.heap p.out = some v ∧
    scalarValue p.expected = some expected ∧ Properties.same v expected = true

theorem observe_iff : observe strict p = some true ↔ Returns strict p := by
  unfold observe Returns
  constructor
  · intro ok
    obtain ⟨first,entry,more⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨final,steps,rest⟩ := Assign.bind_some_iff.mp more
    obtain ⟨v,read,tail⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨w,expected,done⟩ := Assign.bind_some_iff.mp tail
    exact ⟨first,final,v,w,start_iff.mp entry,ArgumentScripts.execute_iff.mp steps,
      read,expected,Option.some.inj done⟩
  · rintro ⟨first,final,v,w,entry,steps,read,expected,eq⟩
    exact Assign.bind_some_iff.mpr ⟨first,start_iff.mpr entry,Assign.bind_some_iff.mpr
      ⟨final,ArgumentScripts.execute_iff.mpr steps,Assign.bind_some_iff.mpr ⟨v,read,
        Assign.bind_some_iff.mpr ⟨w,expected,congrArg some eq⟩⟩⟩⟩

theorem checkCall_iff : checkCall strict p = true ↔ p.admissible = true ∧ Returns strict p := by
  rw [checkCall,Bool.and_eq_true,← observe_iff]
  cases observe strict p with
  | none => exact ⟨fun h => (by cases h.2),fun h => (by cases h.2)⟩
  | some v => exact ⟨fun h => ⟨h.1,congrArg some h.2⟩,fun h => ⟨h.1,Option.some.inj h.2⟩⟩

theorem keeps_binding (v : V) :
    remove ⟨v,false⟩ = (false,some ⟨v,false⟩) := by rfl

theorem remove_result (expected : Bool) : removeArguments expected = (!expected) := by
  cases expected <;> rfl

theorem default_omitted (initial : Scalar) (value : V) (ok : scalarValue initial = some value) :
    prepare (.fallback initial none) = some ⟨[],value,fresh⟩ := by
  rw [prepare,ok]
  rfl

theorem default_undefined (initial supplied : Scalar) (value : V)
    (absent : scalarValue supplied = some .undef) (ok : scalarValue initial = some value) :
    prepare (.fallback initial (some supplied)) = some ⟨[.undef],value,fresh⟩ := by
  rw [prepare,absent]
  change (scalarValue initial).bind _ = _
  rw [ok]
  rfl

end JsProof.Test262.UnmappedScripts
