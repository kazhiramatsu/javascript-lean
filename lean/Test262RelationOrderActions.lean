import Test262RelationOrderEval

/-!
Global declaration instantiation precedes statement execution. Every if in the accepted grammar throws on a failed check. In a try block the sentinel thrown after an unexpected normal result cannot satisfy the admitted handler, so a successful catch requires the tested expression itself to throw.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationOrder
open Values (Text Datum Number)
open Objects

/-- Throw completions are converted to the catch parameter only on entry to
    the catch block. An explicitly thrown primitive is not an Error object. -/
def catchValue : Outcome State Bool → Option (V × Store)
  | (.normal _,_) => none
  | (.typeError,t) =>
    let (i,s) := t.allocate {prototype := some 16}
    some (.object i,s)
  | (.throwValue e,t) => some (e,t)

def handler (v : V) (h : Store) : Caught → Option Store
  | .error id => do
    let i ← root id
    let (.normal true,t) ← instanceOps.run h v (.object i) | none
    pure t
  | .string other expected => do
    guard (v ≠ .primitive (.text other) ∧ v = .primitive (.text expected))
    pure h

def attempt (h : Store) (b : Binary) (c : Caught) : Option Store := do
  let out ← binary h b
  let (value,t) ← catchValue out
  handler value t c

def Attempted (h : Store) (b : Binary) (c : Caught) (t : Store) :=
  ∃ out v s, Evaluated h b out ∧ catchValue out = some (v,s) ∧ handler v s c = some t

theorem attempt_iff {h t b c} : attempt h b c = some t ↔ Attempted h b c t := by
  constructor
  · intro ran
    obtain ⟨out,got,rest⟩ := Assign.bind_some_iff.mp ran
    obtain ⟨⟨v,s⟩,caught,ok⟩ := Assign.bind_some_iff.mp rest
    exact ⟨out,v,s,binary_iff.mp got,caught,ok⟩
  · rintro ⟨out,v,s,got,caught,ok⟩
    exact Assign.bind_some_iff.mpr ⟨out,binary_iff.mpr got,
      Assign.bind_some_iff.mpr ⟨_,caught,ok⟩⟩

theorem abrupt_required {h t b c} (pass : Attempted h b c t) :
    ∃ s, Evaluated h b (.typeError,s) ∨ ∃ e, Evaluated h b (.throwValue e,s) := by
  obtain ⟨⟨r,s⟩,v,u,step,caught,_⟩ := pass
  cases r with
  | normal => cases caught
  | typeError => exact ⟨s,.inl step⟩
  | throwValue e => exact ⟨s,.inr ⟨e,step⟩⟩

def expect (h : Store) (b : Binary) (answer : Bool) : Option Store := do
  let (.normal result,t) ← binary h b | none
  guard (result = answer)
  pure t

theorem expect_iff {h t b answer} :
    expect h b answer = some t ↔ Evaluated h b (.normal answer,t) := by
  constructor
  · intro ok
    obtain ⟨⟨r,s⟩,hit,same⟩ := Assign.bind_some_iff.mp ok
    cases r with
    | normal value =>
      cases answer <;> cases value <;> cases same <;> exact binary_iff.mp hit
    | _ => cases same
  · intro run
    apply Assign.bind_some_iff.mpr
    refine ⟨_,binary_iff.mpr run,?_⟩
    cases answer <;> rfl

def agree (h : Store) (left right : Binary) : Option Store := do
  let (.normal answer,t) ← binary h left | none
  expect t right answer

def Agree (h : Store) (left right : Binary) (u : Store) :=
  ∃ b t, Evaluated h left (.normal b,t) ∧ Evaluated t right (.normal b,u)

theorem agree_iff {h left right u} : agree h left right = some u ↔ Agree h left right u := by
  constructor
  · intro ran
    obtain ⟨⟨r,t⟩,hit,rest⟩ := Assign.bind_some_iff.mp ran
    cases r with
    | normal b => exact ⟨b,t,binary_iff.mp hit,expect_iff.mp rest⟩
    | _ => cases rest
  · rintro ⟨b,t,hit,rest⟩
    exact Assign.bind_some_iff.mpr ⟨_,binary_iff.mpr hit,expect_iff.mpr rest⟩

def target (h : Store) (id : String) : Option ObjectId := do
  let .object i ← lookup h id | none
  guard (22 ≤ i)
  pure i

def absentOwn (h : Store) (id : String) (field : Text) : Option Store := do
  let i ← target h id
  let o ← h.node i
  guard (o.own (.string field) = none)
  pure h

def inspect (h : Store) (id field : String) (rhs : Atom) : Option Store := do
  let i ← target h id
  let (.normal value,s) ← read h i (key field) | none
  let (.normal expected,t) ← atom s rhs | none
  guard (value = expected)
  pure t

def test (h : Store) : Test → Option Store
  | .expect b a => expect h b a
  | .agree b c => agree h b c
  | .ownAbsent id field => absentOwn h id field
  | .value id field rhs => inspect h id field rhs

def Tested (h : Store) (expr : Test) (t : Store) : Prop :=
  match expr with
  | .expect b a => Evaluated h b (.normal a,t)
  | .agree b c => Agree h b c t
  | .ownAbsent id field => absentOwn h id field = some t
  | .value id field rhs => inspect h id field rhs = some t

theorem test_iff {h expr t} : test h expr = some t ↔ Tested h expr t := by
  cases expr with
  | expect => exact expect_iff
  | agree => exact agree_iff
  | _ => exact Iff.rfl

def hoist (h : Store) : Statement → Store
  | .declare id _ => if (lookup h id).isSome then h else bind h id .undef
  | .function id body =>
    let (fn,t) := closure h body
    bind t id (.object fn)
  | _ => h

def prepared (sloppy : Bool) (p : Program) := p.foldl hoist (initial sloppy)

def exec (h : Store) : Statement → Option Store
  | .declare id (some init) => do
    let (.normal v,t) ← atom h init | none
    pure (bind t id v)
  | .put id field rhs => do
    let i ← target h id
    let (.normal v,s) ← atom h rhs | none
    write s i (key field) v
  | .test expr => test h expr
  | .attempt b c => attempt h b c
  | _ => some h

def Executed (h : Store) (st : Statement) (t : Store) : Prop :=
  match st with
  | .test expr => Tested h expr t
  | .attempt b c => Attempted h b c t
  | .put id field rhs => ∃ i v s, target h id = some i ∧ atom h rhs = some (.normal v,s) ∧
      Set dormant s i (key field) v (.object i) s.nodes.length (.normal true,t)
  | _ => exec h st = some t

theorem exec_iff {h st t} : exec h st = some t ↔ Executed h st t := by
  cases st with
  | test => exact test_iff
  | attempt => exact attempt_iff
  | put id field rhs =>
    constructor
    · intro ok
      obtain ⟨i,ref,tail⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨r,s⟩,first,rest⟩ := Assign.bind_some_iff.mp tail
      cases r with
      | normal v => exact ⟨i,v,s,ref,first,write_iff.mp rest⟩
      | _ => cases rest
    · rintro ⟨i,v,s,ref,first,rest⟩
      exact Assign.bind_some_iff.mpr ⟨_,ref,Assign.bind_some_iff.mpr ⟨_,first,write_iff.mpr rest⟩⟩
  | _ => exact Iff.rfl

def run (sloppy : Bool) (p : Program) := ComputedAccess.fold exec (prepared sloppy p) p
def Runs (sloppy : Bool) (p : Program) (last : Store) :=
  ComputedAccess.Steps Executed (prepared sloppy p) p last

theorem run_iff {sloppy p last} : run sloppy p = some last ↔ Runs sloppy p last :=
  ComputedAccess.fold_iff exec_iff

theorem Runs.each {sloppy p last} (ok : Runs sloppy p last) {b a}
    (probe : Statement.test (.expect b a) ∈ p) :
    ∃ h t, Evaluated h b (.normal a,t) :=
  ComputedAccess.Steps.each ok probe

theorem Runs.throws {sloppy p last} (ok : Runs sloppy p last) {b c}
    (probe : Statement.attempt b c ∈ p) :
    ∃ h t, Attempted h b c t :=
  ComputedAccess.Steps.each ok probe

end JsProof.Test262.RelationOrder
