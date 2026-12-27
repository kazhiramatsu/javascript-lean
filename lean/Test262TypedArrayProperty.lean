import Test262TypedArrayPropertySites

/-! A successful complete program supplies the actual descriptor,
the verified literal fields and the effect proof on every matching
ordinary receiver. A witness heap realizes the effect at that address. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayProperties
open Objects TypedArrayBrands BuiltinProbe

inductive Prepared : Store → List Setup → Store → Prop where
  | nil : Prepared h [] h
  | bind : Step h (.bind name init) none r → Prepared r rest t →
      Prepared h (.bind name init :: rest) t
  | same : Operand.eval h x = some v → Operand.eval h y = some v → Prepared h rest t →
      Prepared h (.same x y :: rest) t

variable {h t : Store} {steps : List Setup} {program : Program}
  {p : Place} {e : Expectation}

theorem setup_iff : setup h steps = some t ↔ Prepared h steps t := by
  constructor
  · induction steps generalizing h with
    | nil => intro ok;cases ok;exact .nil
    | cons s rest ih =>
      intro ok
      rw [setup] at ok
      obtain ⟨r,first,done⟩ := Assign.bind_some_iff.mp ok
      cases s with
      | bind name initial =>
        rw [Setup.next] at first
        obtain ⟨⟨event,u⟩,binding,more⟩ := Assign.bind_some_iff.mp first
        cases event with
        | none => cases more;exact .bind (step_iff.mp binding) (ih done)
        | some v => cases more
      | same actual expected =>
        rw [Setup.next] at first
        obtain ⟨a,x,rest⟩ := Assign.bind_some_iff.mp first
        obtain ⟨b,y,eq⟩ := Assign.bind_some_iff.mp rest
        cases same : Properties.same a b with
        | false => rw [same] at eq;cases eq
        | true =>
          rw [same] at eq
          cases eq
          cases (Properties.same_iff a b).mp same
          exact .same x y (ih done)
  · intro ready
    induction ready with
    | nil => rfl
    | bind step _ ih =>
      rw [setup,Setup.next,step_iff.mpr step]
      exact ih
    | same x y _ ih =>
      rw [setup,Setup.next,x]
      dsimp only [Bind.bind,Option.bind]
      rw [y]
      dsimp only [Bind.bind,Option.bind]
      rw [(Properties.same_iff _ _).mpr rfl]
      exact ih

def run (program : Program) : Option (Store × Place × Expectation) := do
  let h ← setup {} program.setup
  let site ← program.final.place h
  let expected ← program.final.expectation h
  guard (site.cell.allowed && agrees expected site.cell.descriptor)
  return (h,site,expected)

def check (program : Program) : Bool := (run program).isSome

structure Checked (program : Program) (h : Store) (p : Place) (e : Expectation) : Prop where
  ready : Prepared {} program.setup h
  found : program.final.place h = some p
  expected : program.final.expectation h = some e
  safe : p.cell.allowed = true
  fields : Matches e p.cell.descriptor
  effects : p.Executes

theorem evaluated_iff : run program = some (h,p,e) ↔ Checked program h p e := by
  constructor
  · intro ok
    rw [run] at ok
    obtain ⟨env,init,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨place,target,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨expected,value,rest⟩ := Assign.bind_some_iff.mp rest
    cases verified : place.cell.allowed && agrees expected place.cell.descriptor with
    | false => rw [verified] at rest;cases rest
    | true =>
      rw [verified] at rest
      cases rest
      rw [Bool.and_eq_true] at verified
      obtain ⟨safe,fields⟩ := verified
      exact ⟨setup_iff.mp init,target,value,safe,agrees_iff.mp fields,executes safe⟩
  · intro ok
    rw [run,setup_iff.mpr ok.ready]
    dsimp only [Bind.bind,Option.bind]
    rw [ok.found]
    dsimp only [Bind.bind,Option.bind]
    rw [ok.expected]
    dsimp only [Bind.bind,Option.bind]
    rw [ok.safe,agrees_iff.mpr ok.fields];rfl

theorem verified_iff : check program = true ↔ ∃ h p e, Checked program h p e := by
  constructor
  · intro ok
    rw [check] at ok
    cases result : run program with
    | none => rw [result] at ok;cases ok
    | some out =>
      obtain ⟨env,place,expected⟩ := out
      exact ⟨_,_,_,evaluated_iff.mp result⟩
  · rintro ⟨env,place,expected,done⟩
    rw [check,evaluated_iff.mpr done];rfl

theorem Checked.realized (ok : Checked program h p e) (call : Calls Unit) :
    p.effect call p.sample := ok.effects.realized call

theorem Checked.unique {other : Place} {alt : Expectation} (ok : Checked program h p e)
    (also : Checked program t other alt) : t = h ∧ other = p ∧ alt = e := by
  cases Option.some.inj ((evaluated_iff.mpr ok).symm.trans (evaluated_iff.mpr also))
  exact ⟨rfl,rfl,rfl⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts body h place expected,
    LexedWith (AccessorScan.lexCut a b) strict effective ts ∧
    parse ts = some body ∧ Checked body h place expected ∧
    ∀ call : Calls Unit, place.effect call place.sample

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : AccessorScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨env,place,expected,done⟩ := verified_iff.mp ok
  exact ⟨a,b,ts,program,env,place,expected,lexedWith _ bind comment tokens strict,parsed,done,done.realized⟩

end JsProof.Test262.TypedArrayProperties
