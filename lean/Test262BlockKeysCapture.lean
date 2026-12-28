import Test262BlockKeysCollect

/-!
In the closure variant, get push on the current receiver before allocating a fresh function and its prototype as the argument. The closure environment stores a per-turn address. The proof connects each actual push to the existing address-based capture theorem.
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

abbrev Entry := ObjectId × ForOf.Lexical.Closure
abbrev Batch := Realm × Memory × List Entry

def capturePush (h : Realm) (a n : Nat) : Option (ObjectId × Realm) := do
  let (.normal fn,t) ← SearchEffects.ops.get h a (EditScripts.key method) | none
  guard (fn = .object (EditScripts.slot method))
  let (i,k) := FunctionNew.ordinary t "" 0
  let (.normal answer,u) ← ArrayUpdate.invoke ops k (request a (.object i)) 2 | none
  guard (answer = num (n+1))
  pure (i,u)

structure Captured (h : Realm) (a n i : Nat) (u t : Realm) : Prop where
  found : SearchEffects.ops.get h a (EditScripts.key method) =
    some (.normal (.object (EditScripts.slot method)),t)
  identity : i = (FunctionNew.ordinary t "" 0).1
  steps : ∃ work, ArrayUpdate.Executes ops (FunctionNew.ordinary t "" 0).2
    (request a (.object i)) (.normal (num (n+1)),u) work ∧ work ≤ 2

theorem capturePush_iff {h a n i u} :
    capturePush h a n = some (i,u) ↔ ∃ t, Captured h a n i u t := by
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
    exact ⟨t,get,rfl,ArrayUpdate.invoke_iff.mp ran⟩
  · rintro ⟨t,get,rfl,steps⟩
    exact repack get (repack (permit rfl) (repack (ArrayUpdate.invoke_iff.mpr steps)
      (repack (permit rfl) rfl)))

theorem Captured.fresh {h a n i u t} (w : Captured h a n i u t) :
    t.node i = none ∧ (FunctionNew.ordinary t "" 0).2.node i =
      some (FunctionNew.ordinaryFunction "" 0 t.nodes.length) := by
  rw [w.identity]
  have made := FunctionNew.pair t "" 0
  exact ⟨made.2.2.1,made.2.2.2.2.1⟩

def capture (a : ObjectId) : List Text → Nat → Memory → Realm → Option Batch
  | [],_,m,h => some (h,m,[])
  | k::ks,n,m,h => do
    let env := m.fresh [] false
    let (id,t) ← capturePush h a n
    let (u,cells,entries) ← capture a ks (n+1) (m.bind false (text k)) t
    pure (u,cells,(id,⟨env,.returning⟩)::entries)

inductive Saved (a : ObjectId) : List Text → Nat → Memory → Realm → Batch → Prop where
  | nil : Saved a [] n m h (h,m,[])
  | cons (call : Captured h a n i t built)
      (rest : Saved a ks (n+1) (m.bind false (text k)) t (u,cells,fs)) :
      Saved a (k::ks) n m h (u,cells,(i,⟨m.fresh [] false,.returning⟩)::fs)

theorem capture_iff {a ks n m h out} : capture a ks n m h = some out ↔ Saved a ks n m h out := by
  induction ks generalizing n m h out with
  | nil =>
    constructor
    · intro ok; cases ok; exact .nil
    · intro ok; cases ok; rfl
  | cons k ks ih =>
    constructor
    · intro ok
      obtain ⟨⟨i,t⟩,got,ok⟩ := unpack ok
      obtain ⟨⟨u,cells,fs⟩,tail,ok⟩ := unpack ok
      cases ok
      obtain ⟨w,step⟩ := capturePush_iff.mp got
      exact .cons step (ih.mp tail)
    · intro ok
      cases ok with
      | cons call tail => exact repack (capturePush_iff.mpr ⟨_,call⟩) (repack (ih.mpr tail) rfl)

theorem Saved.projection {a ks n m h out} (w : Saved a ks n m h out) :
    (out.2.1,out.2.2.map Prod.snd) = collect [] false m (ks.map text) := by
  induction w with
  | nil => rfl
  | cons call rest ih =>
    rw [List.map_cons (f := text),ForOf.Lexical.collect,← ih]
    rfl

theorem Saved.recovered {a ks n m h u cells fs} (w : Saved a ks n m h (u,cells,fs)) :
    ForOf.Lexical.invokeList cells (fs.map Prod.snd) =
      ForOf.Lexical.answers (ks.map text) := by
  have result := ForOf.Lexical.captured [] false m (ks.map text)
  rw [← w.projection] at result
  exact result

end JsProof.Test262.BlockKeys
