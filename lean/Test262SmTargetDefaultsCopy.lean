import Test262SmTargetDefaultsInit

/-!
The default host reveals the source. Direct eval in the caller's strictness produces a distinct ordinary function with the same complete body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetDefaults
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Lexeme)
open AsyncSourceText (Token Stream Tokens take capture literal Definition stringify)
open GeneratorMeta (ascii unpack guarded repack V key flag num str fn hidden)
open FunctionNew (Store deny ordinary ordinaryFunction ordinaryPrototype)
open CallTarget (Frame getNewTarget)

def reflect (available : Bool) (x : Checked) : Option Text :=
  if available then stringify (.literal x.source) else none

theorem reflected (x : Checked) : reflect true x = some x.source := rfl
theorem hidden_source (x : Checked) : reflect false x = none := rfl

def engine : EvalResult.Engine Checked Store where
  parse code := (decode code).map (fun x => .body false x)
  eval direct _ x h := do
    guard direct
    let (id,t) := ordinary h x.params.id 1
    pure (.normal (.object id),t)

def Copy (x : Checked) (strict : Bool) (f : Nat) (h t : Store) (p g : Nat) :=
  Get deny h f (key "toString") (.object f) 2 (.normal (.object 4),h) ∧
  reflect true x = some x.source ∧ Parsed (wrapped x) x ∧
  EvalResult.Performs engine true ⟨strict,true⟩ (.primitive (.text (wrapped x))) h (.normal (.object g)) t ∧
  Made h x.params.id 1 p g t ∧ g ≠ f

theorem copy_iff {x : Checked} {strict f h p} (ok : Active h x.params.id 1 p f) (root : Ready h) :
    decode (wrapped x) = some x ↔ ∃ t q g, Copy x strict f h t q g := by
  constructor
  · intro decoded
    have created := made h x.params.id 1
    refine ⟨_,_,_,ok.toString root,reflected x,decode_iff.mp decoded,?_,created,
      created.distinct ok.function⟩
    have parsed : engine.parse (wrapped x) = some (.body false x) := by
      change (decode (wrapped x)).map _ = _
      rw [decoded];rfl
    exact EvalResult.Performs.complete (text:=wrapped x)
      (c:=.normal (.object (ordinary h x.params.id 1).1)) rfl rfl parsed rfl
  · rintro ⟨_,_,_,_,_,parsed,_⟩
    exact decode_iff.mpr parsed

theorem disabled (strict : Bool) (h : Store) (x : Checked) :
    EvalResult.perform engine false ⟨strict,true⟩ (.primitive (.text (wrapped x))) h = none := rfl

def Group.ok (g : Group) := g.original.ok &&
  (decide (decode (wrapped g.definition) = some g.definition) && g.copy.ok)

structure Round (strict : Bool) (outer : List (Option Frame)) (g : Group)
    (p f : Nat) (h t : Store) : Prop where
  sequence : ∃ u v q copyId,
    Pair strict outer g.definition g.original p f h u ∧
    Copy g.definition strict f u v q copyId ∧
    Pair strict outer g.definition g.copy q copyId v t

variable {strict : Bool} {outer : List (Option Frame)} {g : Group}
  {p f : Nat} {h t : Store}

theorem Round.extended (ok : Round strict outer g p f h t) : Extends h t := by
  obtain ⟨_,_,_,_,a,⟨_,_,_,_,eval,_⟩,b⟩ := ok.sequence
  exact a.extended.trans (eval.extendsBefore.trans b.extended)

theorem round_iff (ok : Active h g.definition.params.id 1 p f) (live : Ready h) :
    Group.ok g = true ↔ ∃ t, Round strict outer g p f h t := by
  rw [Group.ok,Bool.and_eq_true_iff,Bool.and_eq_true_iff,decide_eq_true_iff]
  constructor
  · rintro ⟨a,b,c⟩
    obtain ⟨u,first⟩ := (pair_iff (strict:=strict) (outer:=outer) ok).mp a
    obtain ⟨v,q,id,copy⟩ :=
      (copy_iff (strict:=strict) (ok.kept first.extended) (live.kept first.extended)).mp b
    obtain ⟨t,second⟩ := (pair_iff (strict:=strict) (outer:=outer) copy.2.2.2.2.1.binding).mp c
    exact ⟨t,⟨⟨_,_,_,_,first,copy,second⟩⟩⟩
  · rintro ⟨t,run⟩
    obtain ⟨u,v,q,id,first,copy,second⟩ := run.sequence
    exact ⟨(pair_iff first.code).mpr ⟨u,first⟩,decode_iff.mpr copy.2.2.1,
      (pair_iff second.code).mpr ⟨t,second⟩⟩

end JsProof.Test262.SmTargetDefaults
