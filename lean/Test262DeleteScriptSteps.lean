import Test262DeleteScriptLaws

/-!
The caught form requires three separate completions. The write and
delete must finish normally, and the following GetValue must throw an
instance of the original ReferenceError prototype.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.DeleteScript
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentVariable (global scope Target ctx)
open Objects.Compound.Property (Expression)
open Objects.Compound.Env (Record)
open CompoundAccess (constant)
open JsProof.Test262.Runtime (Lexeme)

def caught (strict : Bool) (x : String) (v : V) (h : World) : Option World := do
  let t ← write strict (.binding x) (.literal v) h
  let (result,u) ← (Expr.remove (.name x)).result strict t
  guard (decide (result = flag true))
  let (.throwValue (.object id),z) ← AssignmentVariable.read strict x u | none
  let obj ← z.node id
  let .object proto ← ObjectBox.read z CompoundEnv.ctor (key "prototype") | none
  guard (decide (obj.prototype = some proto))
  return z

def Caught (strict : Bool) (x : String) (v : V) (h z : World) : Prop :=
  ∃ t u id obj proto, Written strict (.binding x) (.literal v) h t ∧
    Removed strict (.name x) t (flag true) u ∧
    AssignmentVariable.read strict x u = some (.throwValue (.object id),z) ∧
    z.node id = some obj ∧ ObjectBox.read z CompoundEnv.ctor (key "prototype") =
      some (.object proto) ∧ obj.prototype = some proto

variable {strict : Bool} {h t u : World} {x : String} {v : V} {stmt : Statement}

theorem caught_iff : caught strict x v h = some u ↔ Caught strict x v h u := by
  unfold caught
  constructor
  · intro ok
    obtain ⟨_,set,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,removed,ok⟩ := unpack ok
    obtain ⟨_,eq,ok⟩ := unpack ok
    rw [of_decide_eq_true (guarded eq)] at removed
    obtain ⟨⟨exit,_⟩,read,ok⟩ := unpack ok
    cases exit <;> try cases ok
    rename_i err
    cases err <;> try cases ok
    obtain ⟨_,node,ok⟩ := unpack ok
    obtain ⟨proto,lookup,ok⟩ := unpack ok
    cases proto <;> try cases ok
    obtain ⟨_,chain,done⟩ := unpack ok
    cases done
    exact ⟨_,_,_,_,_,written_iff.mp set,removed_iff.mp removed,read,node,lookup,
      of_decide_eq_true (guarded chain)⟩
  · rintro ⟨_,_,_,_,_,set,removed,read,node,lookup,chain⟩
    refine repack (written_iff.mpr set) (repack (removed_iff.mpr removed)
      (repack (x := ()) ?_ (repack read (repack node (repack lookup (repack (x := ()) ?_ rfl))))))
    · rw [decide_eq_true rfl];rfl
    · rw [decide_eq_true chain];rfl

def Compare.accepts (left right : V) : Compare → Bool
  | .same => decide (left = right)
  | .eq => ObjectBox.strict left right
  | .ne => !ObjectBox.strict left right

def step (strict : Bool) (h : World) : Statement → Option World
  | .declare _ none | .function _ => some h
  | .declare name (some e) => write strict (.binding name) e h
  | .callback => install strict h "foo"
  | .set target e => write strict target e h
  | .discard e => (e.result strict h).map Prod.snd
  | .expect e cmp expected _ => do
    let (got,t) ← e.result strict h
    guard (cmp.accepts got expected)
    return t
  | .caught x v => caught strict x v h

def Step (strict : Bool) (h t : World) : Statement → Prop
  | .declare _ none | .function _ => t = h
  | .declare name (some e) => Written strict (.binding name) e h t
  | .callback => install strict h "foo" = some t
  | .set target e => Written strict target e h t
  | .discard e => ∃ v, e.result strict h = some (v,t)
  | .expect e cmp expected _ => ∃ got, e.result strict h = some (got,t) ∧
      cmp.accepts got expected = true
  | .caught x v => Caught strict x v h t

theorem step_iff : step strict h stmt = some t ↔ Step strict h t stmt := by
  cases stmt with
  | caught => exact caught_iff
  | set => exact written_iff
  | callback => exact Iff.rfl
  | function =>
    constructor
    · intro ok;cases ok;rfl
    · intro eq;cases eq;rfl
  | declare _ init =>
    cases init with
    | some => exact written_iff
    | none =>
      constructor
      · intro ok;cases ok;rfl
      · intro eq;cases eq;rfl
  | discard =>
    constructor
    · intro ok
      obtain ⟨⟨v,_⟩,hit,done⟩ := Assign.map_some ok
      cases done
      exact ⟨v,hit⟩
    · rintro ⟨_,hit⟩
      rw [step,hit];rfl
  | expect =>
    constructor
    · intro ok
      obtain ⟨⟨_,_⟩,read,ok⟩ := unpack ok
      obtain ⟨_,yes,done⟩ := unpack ok
      cases done
      exact ⟨_,read,guarded yes⟩
    · rintro ⟨_,read,yes⟩
      rw [step]
      refine repack read (repack (x := ()) ?_ rfl)
      rw [yes]; rfl

def steps (strict : Bool) (h : World) : List Statement → Option World
  | [] => some h
  | s::ss => do steps strict (← step strict h s) ss

inductive Steps (strict : Bool) : World → List Statement → World → Prop where
  | done {h : World} : Steps strict h [] h
  | next {h t u : World} : Step strict h t s → Steps strict t rest u → Steps strict h (s::rest) u

theorem steps_iff {ss : List Statement} :
    steps strict h ss = some t ↔ Steps strict h ss t := by
  induction ss generalizing h with
  | nil =>
    constructor
    · intro ok;cases ok;exact .done
    · intro ok;cases ok;rfl
  | cons s ss ih =>
    rw [steps]
    constructor
    · intro ok
      obtain ⟨_,first,more⟩ := unpack ok
      exact .next (step_iff.mp first) (ih.mp more)
    · intro ok
      cases ok with
      | next first more => exact repack (step_iff.mpr first) (ih.mpr more)
end JsProof.Test262.DeleteScript
