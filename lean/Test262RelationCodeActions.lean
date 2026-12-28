import Test262RelationCodeCreate

/-!
The projected direct eval programs have no local declarations and use the original builtins in either caller mode. Each call threads the heap, including fresh object literals. Dynamic constructors are ordinary functions whose body executes only on construction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationCode
open Values (Text Datum Number)
open RelationOrder (Statement Operator Binary Body Term Atom Store V key units read write)

open Objects
open ComputedAccess (fold Steps fold_iff)

def eval (h : Store) (probe : Probe) : Option Store := do
  let b ← Inner.parseEval probe.source
  RelationOrder.expect h b probe.expected

def Evaluated (h : Store) (probe : Probe) (t : Store) :=
  ∃ b, Inner.parseEval probe.source = some b ∧ RelationOrder.Evaluated h b (.normal probe.expected,t)

theorem eval_iff {h t probe} : eval h probe = some t ↔ Evaluated h probe t := by
  constructor
  · intro ran
    obtain ⟨b,parsed,done⟩ := Assign.bind_some_iff.mp ran
    exact ⟨b,parsed,RelationOrder.expect_iff.mp done⟩
  · rintro ⟨b,parsed,done⟩
    exact Assign.bind_some_iff.mpr ⟨b,parsed,RelationOrder.expect_iff.mpr done⟩

def inspect (h : Store) (obj : ObjectId) (k : Key) (expected : V) : Option Store := do
  let (.normal actual,s) ← read h obj k | none
  guard (actual = expected)
  pure s

theorem inspect_iff {h t obj k expected} : inspect h obj k expected = some t ↔
    Get RelationOrder.dormant h obj k (.object obj) h.nodes.length (.normal expected,t) := by
  constructor
  · intro ok
    obtain ⟨⟨r,s⟩,got,matched⟩ := Assign.bind_some_iff.mp ok
    cases r with
    | normal v =>
      by_cases eq : v = expected
      · subst v
        simp only [guard,ite_true,Option.bind_eq_bind,Option.bind_some,pure] at matched
        cases matched
        exact RelationOrder.read_iff.mp got
      · simp only [guard,ite_eq_right eq,Option.bind_eq_bind,Option.bind_none,failure] at matched
        cases matched
    | _ => cases matched
  · intro got
    refine Assign.bind_some_iff.mpr ⟨_,RelationOrder.read_iff.mpr got,?_⟩
    simp only [guard,ite_true,Option.bind_eq_bind,Option.bind_some,pure]

def both (fn obj : String) (name : Text) (h : Store) : Option Store := do
  let i ← RelationOrder.target h obj
  let ctor ← RelationOrder.lookup h fn
  let s ← inspect h i (key "constructor") ctor
  inspect s i (key "name") (.primitive (.text name))

def Compared (fn obj : String) (name : Text) (h t : Store) :=
  ∃ i ctor s, RelationOrder.target h obj = some i ∧ RelationOrder.lookup h fn = some ctor ∧
    Get RelationOrder.dormant h i (key "constructor") (.object i) h.nodes.length (.normal ctor,s) ∧
    Get RelationOrder.dormant s i (key "name") (.object i) s.nodes.length (.normal (.primitive (.text name)),t)

theorem both_iff {fn obj name h t} :
    both fn obj name h = some t ↔ Compared fn obj name h t := by
  constructor
  · intro ok
    obtain ⟨i,first,tail⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨ctor,binding,tail⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨s,ref,seen⟩ := Assign.bind_some_iff.mp tail
    exact ⟨i,ctor,s,first,binding,inspect_iff.mp ref,inspect_iff.mp seen⟩
  · rintro ⟨i,ctor,s,first,binding,ref,seen⟩
    exact Assign.bind_some_iff.mpr ⟨_,first,Assign.bind_some_iff.mpr ⟨_,binding,
      Assign.bind_some_iff.mpr ⟨_,inspect_iff.mpr ref,inspect_iff.mpr seen⟩⟩⟩

def execute (fn : String) (id : ObjectId) (h : Store) : Op → Option Store
  | .base st => RelationOrder.exec h st
  | .edit c => edit h id c
  | .both obj name => both fn obj name h

def Executed (fn : String) (id : ObjectId) (h : Store) (op : Op) (t : Store) : Prop :=
  match op with
  | .base st => RelationOrder.Executed h st t
  | .edit c => Changed h id c t
  | .both obj name => Compared fn obj name h t

theorem exec_iff {fn id h op t} :
    execute fn id h op = some t ↔ Executed fn id h op t := by
  cases op with
  | base => exact RelationOrder.exec_iff
  | edit => exact edit_iff
  | both => exact both_iff

def run (loose : Bool) : Program → Option Store
  | .direct calls => fold eval (RelationOrder.initial loose) calls
  | .factory f => do
    let (id,h) ← construct f (prepared loose f)
    fold (execute f.name id) h f.rest

def Runs (loose : Bool) (p : Program) (last : Store) : Prop :=
  match p with
  | .direct calls => Steps Evaluated (RelationOrder.initial loose) calls last
  | .factory f => ∃ id h, Built f (prepared loose f) id h ∧ Steps (Executed f.name id) h f.rest last

theorem run_iff {loose p last} : run loose p = some last ↔ Runs loose p last := by
  cases p with
  | direct => exact fold_iff eval_iff
  | factory f =>
    constructor
    · intro ok
      obtain ⟨⟨id,h⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
      exact ⟨id,h,construct_iff.mp made,(fold_iff exec_iff).mp rest⟩
    · rintro ⟨id,h,made,rest⟩
      exact Assign.bind_some_iff.mpr ⟨_,construct_iff.mpr made,(fold_iff exec_iff).mpr rest⟩

theorem Runs.each {loose last calls} (ok : Runs loose (.direct calls) last)
    {probe} (item : probe ∈ calls) :
    ∃ h t b, Inner.parseEval probe.source = some b ∧ RelationOrder.Evaluated h b (.normal probe.expected,t) :=
  Steps.each ok item

theorem Runs.steps {loose last f} (ok : Runs loose (.factory f) last)
    {op} (item : op ∈ f.rest) :
    ∃ id h t, id = (prepared loose f).nodes.length ∧ Executed f.name id h op t := by
  obtain ⟨id,s,made,rest⟩ := ok
  obtain ⟨h,t,ran⟩ := Steps.each rest item
  exact ⟨id,h,t,made.fresh.1,ran⟩

theorem invalid_prototype {h : Store} {id value} {d : Datum}
    (method : Get RelationOrder.dormant h id RelationOrder.tag (.object id)
      h.nodes.length (.normal (.object RelationOrder.method),h))
    (fn : RelationOrder.callable h id = true)
    (proto : Get RelationOrder.dormant h id (key "prototype") (.object id)
      h.nodes.length (.normal (.primitive d),h)) :
    RelationOrder.instanceOps.run h (.object value) (.object id) = some (.typeError,h) := by
  apply (RelationOrder.inherited method).mpr
  have path : HasInstance.route RelationOrder.ordinary h (.object id) (.object value) =
      .inspect id value := by
    change (if RelationOrder.callable h id then _ else _) = _
    rw [ite_eq_left fn]; rfl
  rw [HasInstance.ResultOf,path]
  exact ⟨_,RelationOrder.read_iff.mpr proto,.invalid (by intro j e; cases e)⟩

end JsProof.Test262.RelationCode
