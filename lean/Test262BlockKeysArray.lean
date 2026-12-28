import Test262BlockKeysWalk

/-!
Construct fresh output arrays, read push on the actual receiver and execute its two element/length edits. Every push must return the new length. The supported worlds have no user hooks on the output arrays or their prototypes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockKeys
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take numberToken textToken)
open FunctionNew.Read (Reader)
open Objects
open Objects.ForIn (Walk still start Visible)
open ForOf.Lexical (Memory Closure Answer collect)
open EditScripts (Realm ops)

def empty (h : Realm) : ObjectId × Realm :=
  let o := Arrays.build (some ArrayScripts.arrayProto) 0 []
  let (_,t) := ArrayScripts.allocate (SearchEffects.project h) o
  (h.nodes.length,SearchEffects.merge h t)

theorem allocated (h : Realm) :
    let (i,t) := empty h
    h.node i = none ∧ t.node i = some (Arrays.build (some ArrayScripts.arrayProto) 0 []) ∧
      ArrayScripts.isArray (SearchEffects.project t) i = true := by
  dsimp only
  refine ⟨Heap.allocate_fresh h (Arrays.build (some ArrayScripts.arrayProto) 0 []),
    Heap.node_allocate h _,?_⟩
  change (h.nodes.length :: h.extra.base.arrays).contains h.nodes.length = true
  rw [List.contains_cons,Bool.or_eq_true]
  exact Or.inl (Nat.beq_refl _)

def read (h : Realm) (i : ObjectId) (k : Key) : Option V := do
  match ← search h i k h.nodes.length with
  | none => pure .undef
  | some ⟨_,.data v _ _ _⟩ => pure v
  | _ => none

theorem read_access {h i k v} (ok : read h i k = some v) :
    Get SearchEffects.total h i k (.object i) h.nodes.length (.normal v,h) := by
  obtain ⟨hit,look,ok⟩ := unpack ok
  rw [get_iff,Objects.get,look]
  cases hit with
  | none => cases ok; rfl
  | some f =>
    obtain ⟨_,descriptor⟩ := f
    cases descriptor <;> cases ok
    rfl

def method := ArrayUpdate.Method.ends .push

def request (i : ObjectId) (v : V) : ArrayUpdate.Request :=
  ⟨method,.object i,[v]⟩

def push (h : Realm) (i n : Nat) (v : V) : Option Realm := do
  let (.normal fn,t) ← SearchEffects.ops.get h i (EditScripts.key method) | none
  guard (fn = .object (EditScripts.slot method))
  let (.normal answer,u) ← ArrayUpdate.invoke ops t (request i v) 2 | none
  guard (answer = num (n+1))
  pure u

structure Pushed (h : Realm) (i n : Nat) (v : V) (t u : Realm) : Prop where
  found : SearchEffects.ops.get h i (EditScripts.key method) =
    some (.normal (.object (EditScripts.slot method)),t)
  steps : ∃ work, ArrayUpdate.Executes ops t (request i v) (.normal (num (n+1)),u) work ∧ work ≤ 2

theorem push_iff {h i n v u} :
    push h i n v = some u ↔ ∃ t, Pushed h i n v t u := by
  constructor
  · intro ok
    obtain ⟨⟨c,t⟩,get,ok⟩ := unpack ok
    cases c <;> try cases ok; done
    obtain ⟨_,target,ok⟩ := unpack ok
    obtain ⟨⟨result,w⟩,ran,ok⟩ := unpack ok
    cases result <;> try cases ok; done
    obtain ⟨_,length,ok⟩ := unpack ok
    cases ok
    rw [allowed target] at get
    rw [allowed length] at ran
    exact ⟨t,get,ArrayUpdate.invoke_iff.mp ran⟩
  · rintro ⟨t,w⟩
    exact repack w.found (repack (permit rfl) (repack (ArrayUpdate.invoke_iff.mpr w.steps)
      (repack (permit rfl) rfl)))

theorem Pushed.lookup {h i n v t u} (w : Pushed h i n v t u) :
    Get SearchEffects.total h i (EditScripts.key method) (.object i) h.nodes.length
      (.normal (.object (EditScripts.slot method)),t) := SearchEffects.get_sound w.found

end JsProof.Test262.BlockKeys
