import Test262StringPrimitiveGuardInputs

/-! Traverse every dense row in order, mutating real prototypes in
one heap. The Symbol tail installs another method but leaves it in
place after the caught TypeError. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringPrimitiveGuard
open Values (Text)
open Objects
open Objects.Strings
open StringScripts (State World codec operations initial)

def step (m : Form) (msg : Template) (h : World) (r : Row) : Option World := do
  if r.family.accepts r.input then
    let (_,t) ← install h r.family.id
    let s ← codec.render r.input
    if allowed s then
      let u ← erase t r.family.id
      if allowed (msg.fill r.family) && Harness.same (m.answer s) r.expected then
        return u
      else none
    else none
  else none

def Step (m : Form) (msg : Template) (h : World) (r : Row) (u : World) :=
  Valid r.family r.input ∧
    ∃ fn t s, Installed h r.family.id fn t ∧
      Insulated m r.input r.expected s ∧
      Executes operations t (m.plan (.primitive r.input) [])
        ⟨.normal r.expected,t,[.text (.primitive r.input) (.normal s)]⟩ ∧
      Erased t r.family.id u ∧ Text.Representable (msg.fill r.family) ∧
      Harness.same (m.answer s) r.expected = true

theorem stepped (hit : step m msg h r = some u) : Step m msg h r u := by
  rw [step] at hit
  split at hit
  next yes =>
    obtain ⟨⟨fn,t⟩,put,rest⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨s,render,more⟩ := Assign.bind_some_iff.mp rest
    split at more
    next legal =>
      obtain ⟨v,gone,last⟩ := Assign.bind_some_iff.mp more
      split at last
      next accepted =>
        cases last
        obtain ⟨diagnostic,same⟩ := (Bool.and_eq_true ..).mp accepted
        have validRow := valid yes
        have pureRun := insulated validRow render legal same
        exact ⟨validRow,fn,t,s,installation put,pureRun,pureRun.2.2.2 operations t rfl,
          erased gone,allowed_iff.mp diagnostic,same⟩
      next => cases last
    next => cases more
  next => cases hit

def walk (m : Form) (msg : Template) (h : World) : List Row → Option World
  | [] => some h
  | r :: rs => do
    let t ← step m msg h r
    walk m msg t rs

inductive Walked (m : Form) (msg : Template) : World → List Row → World → Prop where
  | done : Walked m msg h [] h
  | more : Step m msg h r t → Walked m msg t rs u → Walked m msg h (r :: rs) u

theorem walked (hit : walk m msg h rs = some u) : Walked m msg h rs u := by
  induction rs generalizing h with
  | nil => cases hit;exact .done
  | cons r rs ih =>
    obtain ⟨t,first,rest⟩ := Assign.bind_some_iff.mp hit
    exact .more (stepped first) (ih rest)

def SymbolCase (m : Form) (h : World) :=
  ∃ fn t id u, Installed h 19 fn t ∧
    StringScripts.atom (.symbol none) t = some (.symbol id,u) ∧
    id = 13+t.extra.issued ∧ u.extra.issued = t.extra.issued+1 ∧
    StringScripts.wrapperPrototype (.symbol id) = some 19 ∧
    ∀ ops : Ops State, Executes ops u (m.plan (.symbol id) [])
      ⟨.typeError,u,[.text (.symbol id) .typeError]⟩

theorem symbol_case (m : Form) (ok : (install h 19).isSome = true) : SymbolCase m h := by
  cases hit : install h 19 with
  | none => rw [hit] at ok;cases ok
  | some pair =>
    obtain ⟨fn,t⟩ := pair
    exact ⟨fn,t,13+t.extra.issued,{t with extra.issued := t.extra.issued+1},
      installation hit,rfl,rfl,rfl,rfl,fun ops => Form.symbol m _ ops _⟩

def check (p : Program) :=
  !p.rows.isEmpty && decide (p.rows.length < 4294967296) && allowed p.symbolMessage &&
    match walk p.method p.message initial p.rows with
    | none => false
    | some h => (install h 19).isSome

def Verified (p : Program) :=
  StringForm.library.Specified ∧ p.rows.isEmpty = false ∧ p.rows.length < 4294967296 ∧
    Text.Representable p.symbolMessage ∧
    ∃ h, Walked p.method p.message initial p.rows h ∧ SymbolCase p.method h

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_true_eq] at ok
  obtain ⟨⟨⟨nonempty,small⟩,message⟩,rest⟩ := ok
  refine ⟨StringForm.specified,nonempty,small,allowed_iff.mp message,?_⟩
  split at rest
  next => cases rest
  next h hit => exact ⟨h,walked hit,symbol_case _ rest⟩

end JsProof.Test262.StringPrimitiveGuard
