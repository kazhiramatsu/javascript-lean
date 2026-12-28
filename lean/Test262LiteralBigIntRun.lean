import Test262LiteralBigIntCall

/-!
Run all four operations in source order, keeping each allocation for the next expression. The ordinary and inherited calls and both data reads have separate proofs. Each assertion compares only primitives and is terminal on failure. Therefore a successful run requires all four comparisons.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralBigInt
open Values (Text Datum)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn unpack repack)
open LiteralMethod (Closure Registry fresh retrieve Probe)

open Objects (Search search search_iff)
open Objects.ClassDefinition (Defined install install_iff)

structure Evaluation where
  field : V
  ordinary : Call
  prototype : Call
  binding : V
  heap : Store

def field (p : Program) : Option (V × Store) := do
  let s ← label p.field
  let (id,t) ← create initial s (bit p.initial)
  let (_,v) ← read t id (.string p.via)
  pure (v,t)

def binding (h : Store) (p : Program) : Option (V × Store) := do
  let (id,t) ← create h p.name (text p.value)
  let s ← label p.pattern
  let (_,v) ← read t id (.string s)
  pure (v,t)

def execute (strict : Bool) (p : Program) : Option Evaluation := do
  let (v,t) ← field p
  let (a,u) ← doMethod strict t p.ordinary
  let (b,w) ← doClass u p.derivedRead
  let (bound,last) ← binding w p
  pure ⟨v,a,b,bound,last⟩

theorem firstKey {p v t} (ok : field p = some (v,t)) :
    ∃ s id, Canonical p.field s ∧ create initial s (bit p.initial) = some (id,t) ∧
    ∀ hooks, Objects.Get hooks t id (.string p.via) (.object id)
      (t.nodes.length+1) (.normal v,t) := by
  obtain ⟨s,lex,ok⟩ := unpack ok
  obtain ⟨⟨id,w⟩,made,ok⟩ := unpack ok
  obtain ⟨⟨i,out⟩,seen,ok⟩ := unpack ok
  cases ok
  exact ⟨s,id,(label_iff.mp lex).2,made,(ordinary_get seen).2⟩

theorem extracted {p v h t} (ok : binding h p = some (v,t)) :
    ∃ s id, Canonical p.pattern s ∧ create h p.name (text p.value) = some (id,t) ∧
    ∀ hooks, Objects.Get hooks t id (.string s) (.object id)
      (t.nodes.length+1) (.normal v,t) := by
  obtain ⟨⟨id,w⟩,made,ok⟩ := unpack ok
  obtain ⟨s,lex,ok⟩ := unpack ok
  obtain ⟨⟨i,out⟩,seen,ok⟩ := unpack ok
  cases ok
  exact ⟨s,id,(label_iff.mp lex).2,made,(ordinary_get seen).2⟩

def Ordered (strict : Bool) (p : Program) (r : Evaluation) :=
  ∃ t u w, field p = some (r.field,t) ∧ doMethod strict t p.ordinary = some (r.ordinary,u) ∧
    doClass u p.derivedRead = some (r.prototype,w) ∧ binding w p = some (r.binding,r.heap)

theorem execute_iff {strict p r} : execute strict p = some r ↔ Ordered strict p r := by
  constructor
  · intro ok
    obtain ⟨⟨v,t⟩,f,ok⟩ := unpack ok
    obtain ⟨⟨a,u⟩,o,ok⟩ := unpack ok
    obtain ⟨⟨b,w⟩,c,ok⟩ := unpack ok
    obtain ⟨⟨x,last⟩,bound,ok⟩ := unpack ok
    cases ok
    exact ⟨t,u,w,f,o,c,bound⟩
  · rintro ⟨t,u,w,f,o,c,bound⟩
    exact repack f (repack o (repack c (repack bound rfl)))

theorem receivers {strict p r} (ok : Ordered strict p r) :
    r.ordinary.receiver = r.ordinary.owner ∧ r.ordinary.returned = p.ordinary.body ∧
    r.prototype.receiver ≠ r.prototype.owner ∧ r.prototype.returned = p.derivedRead.body := by
  obtain ⟨_,_,_,_,a,b,_⟩ := ok
  obtain ⟨own,first,_⟩ := objectDispatch a
  obtain ⟨_,_,_,_,_,_,_,_,_,ne,same,second,_⟩ := classDispatch b
  exact ⟨own,first,fun eq => ne (eq.trans same),second⟩

def probes (p : Program) (r : Evaluation) : List Probe :=
  [.same r.field (bit p.expected),.same (text r.ordinary.returned) (text p.ordinary.expected),
    .same (text r.prototype.returned) (text p.derivedRead.expected),.same r.binding (text p.bound)]

def Runs (strict : Bool) (p : Program) (r : Evaluation) :=
  Ordered strict p r ∧ ∀ probe ∈ probes p r, Probe.Holds probe

def succeeds (mode : Bool) (p : Program) : Bool :=
  match execute mode p with
  | some r => LiteralMethod.matchesAll (probes p r)
  | none => false

theorem succeeds_iff {p mode} : succeeds mode p = true ↔ ∃ r, Runs mode p r := by
  constructor
  · intro ok
    unfold succeeds at ok
    split at ok
    next r ran => exact ⟨r,execute_iff.mp ran,LiteralMethod.every.mp ok⟩
    next => cases ok
  · rintro ⟨r,steps,checks⟩
    rw [succeeds,execute_iff.mpr steps]
    exact LiteralMethod.every.mpr checks

theorem observed {mode p r} (ok : Runs mode p r) :
    r.field = bit p.expected ∧ p.ordinary.body = p.ordinary.expected ∧
    p.derivedRead.body = p.derivedRead.expected ∧ r.binding = text p.bound := by
  obtain ⟨_,ordinary,_,proto⟩ := receivers ok.1
  have a : text r.ordinary.returned = text p.ordinary.expected := ok.2 _ (.tail _ (.head _))
  have b : text r.prototype.returned = text p.derivedRead.expected :=
    ok.2 _ (.tail _ (.tail _ (.head _)))
  rw [ordinary] at a
  rw [proto] at b
  exact ⟨ok.2 _ (.head _),Datum.text.inj (Objects.Value.primitive.inj a),
    Datum.text.inj (Objects.Value.primitive.inj b),ok.2 _ (.tail _ (.tail _ (.tail _ (.head _))))⟩

end JsProof.Test262.LiteralBigInt
