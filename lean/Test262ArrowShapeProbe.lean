import Test262ArrowShapePublish

/-!
No constructor is installed by arrow evaluation. The new check does not
read a prototype. A separate in test follows two ordinary prototype links.
Each probe creates its own anonymous arrow. Object comparisons use identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowShape
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open Classes.Restricted (RestrictedKey)
open GeneratorMeta (fn flag)

/-- OrdinaryFunctionCreate installs [[Call]]. Arrows do not run
MakeConstructor. The internal method check is independent of properties. -/
structure Internal where
  call : Option Body
  construct : Option Body

def slots (b : Body) : Internal := ⟨some b,none⟩

inductive Gate where
  | typeError
  | construct (code : Body)

def evaluateNew (s : Internal) :=
  match s.construct with
  | none => Gate.typeError
  | some code => Gate.construct code

theorem no_construct (b : Body) :
    (slots b).call = some b ∧ evaluateNew (slots b) = .typeError := ⟨rfl,rfl⟩

inductive Query where
  | extensible
  | typeOf
  | parent
  | hasPrototype
  | construct
  deriving Repr, Lean.ToExpr

inductive Answer where
  | primitive (value : Datum)
  | object (id : ObjectId)
  | typeError
  deriving Repr, DecidableEq, Lean.ToExpr

def Query.answer : Query → Answer
  | .extensible => .primitive (.flag true)
  | .typeOf => .primitive (.text (ascii "function"))
  | .parent => .object 1
  | .hasPrototype => .primitive (.flag false)
  | .construct => .typeError

def ask (h : Store) (i : ObjectId) (s : Internal) (q : Query) : Option Answer := do
  let o ← h.node i
  match q with
  | .extensible => pure (.primitive (.flag o.extensible))
  | .typeOf => pure (.primitive (.text (ascii (if s.call.isSome then "function" else "object"))))
  | .parent => pure (.object (← o.prototype))
  | .hasPrototype =>
    let hit ← Objects.search h i (key "prototype") 3
    pure (.primitive (.flag hit.isSome))
  | .construct =>
    let .typeError := evaluateNew s | none
    pure .typeError

theorem Live.answers {l h i name b} (s : Live l h i name b) (q : Query) :
    ask h i (slots b) q = some q.answer := by
  refine repack s.target ?_
  cases q with
  | hasPrototype => exact repack s.prototype.run rfl
  | _ => rfl

def compare : Answer → Answer → Bool
  | .primitive a,.primitive b => Harness.same a b
  | .object i,.object j => decide (i = j)
  | .typeError,.typeError => true
  | _,_ => false

theorem compare_iff (a b : Answer) : compare a b = true ↔ a = b := by
  cases a <;> cases b <;> simp only [compare,Harness.same_iff,decide_eq_true_eq,
    Answer.primitive.injEq,Answer.object.injEq,reduceCtorEq,iff_self]

structure Probe where
  query : Query
  expected : Answer
  deriving Repr, Lean.ToExpr

def observe (h : Store) (p : Probe) : Option Store := do
  let (i,t) := create h "" .empty
  let answer ← ask t i (slots .empty) p.query
  guard (compare answer p.expected = true)
  pure t

structure Probed (l : Layout) (h : Store) (p : Probe) (t : Store) : Prop where
  fresh : ∃ i, create h "" .empty = (i,t) ∧ h.node i = none ∧ Live l t i "" .empty ∧
    ask t i (slots .empty) p.query = some p.expected
  answered : p.query.answer = p.expected

theorem observe_iff {h l p u} (s : Anchored l h) :
    observe h p = some u ↔ Probed l h p u := by
  constructor
  · intro ok
    rw [observe] at ok
    obtain casesReady := created s "" .empty
    cases built : create h "" .empty with
    | mk i t =>
      rw [built] at casesReady ok
      obtain ⟨new,live,_⟩ := casesReady
      obtain ⟨a,read,after⟩ := unpack ok
      obtain ⟨_,compare,done⟩ := unpack after
      cases Option.some.inj done
      have same := (compare_iff _ _).mp (allowed compare)
      rw [same] at read
      exact ⟨⟨i,built,new,live,read⟩,Option.some.inj ((live.answers p.query).symm.trans read)⟩
  · rintro ⟨⟨i,built,_,_,read⟩,_⟩
    rw [observe,built]
    exact repack read (repack (permit ((compare_iff _ _).mpr rfl)) rfl)

def series (h : Store) : List Probe → Option Store
  | [] => some h
  | a::as => do series (← observe h a) as

inductive Series (l : Layout) : Store → List Probe → Store → Prop where
  | nil : Series l h [] h
  | cons : Probed l h p t → Series l t ps u → Series l h (p::ps) u

theorem series_iff {l h ps u} (s : Anchored l h) :
    series h ps = some u ↔ Series l h ps u := by
  constructor
  · induction ps generalizing h with
    | nil => intro ok; cases ok; exact .nil
    | cons a rest ih =>
      intro ok
      obtain ⟨t,ev,done⟩ := unpack ok
      have probed := (observe_iff s).mp ev
      obtain ⟨_,_,_,live,_⟩ := probed.fresh
      exact .cons probed (ih live.toAnchored done)
  · intro sequence
    induction sequence with
    | nil => rfl
    | cons probed _ ih =>
      obtain ⟨_,_,_,live,_⟩ := probed.fresh
      exact repack ((observe_iff s).mpr probed) (ih live.toAnchored)

theorem Series.correct {l h ps u} (steps : Series l h ps u) {p} (member : p ∈ ps) :
    p.query.answer = p.expected := by
  induction steps with
  | nil => cases member
  | cons ready _ ih =>
    cases member with
    | head => exact ready.answered
    | tail _ more => exact ih more

end JsProof.Test262.ArrowShape
