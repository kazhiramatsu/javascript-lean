import Test262ChainKeyLex
import Test262CompoundNumbers
import ObjectArrayWrite

/-!
Comma evaluation and non-index property writes. The comma prefix may allocate. The final decimal key carries exact binary64 rounding, spell-out and read-back guarantees.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainKey
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (State World fetch put fresh record initial keyOf data writeNew Ops Link run Runs run_iff)

inductive Term where
  | lit (value : Datum)
  | decimal (whole digit : Nat)
  | localName (x : String)
  | empty
  | divide (n d : Nat)
  | offset (n : Nat)
  deriving Lean.ToExpr

def evaluate (h : World) : Term → Option (V × World)
  | .lit d => some (.primitive d,h)
  | .decimal w d => do
    let x ← Decimal.ofRatio false (w*10+d) 10
    pure (.primitive (.number x),h)
  | .localName name => do pure (← fetch h name,h)
  | .empty =>
    let (id,t) := fresh h []
    some (.object id,t)
  | .divide n d => do
    let x ← Compound.ArithmeticNumber.quotient (.ofNat n) (.ofNat d)
    pure (.primitive (.number x),h)
  | .offset n => do
    let .primitive (.number i) ← fetch h "i" | none
    let x ← Compound.ArithmeticNumber.sum i (.ofNat n)
    pure (.primitive (.number x),h)

theorem decimal_key {h t w d v k} (ok : evaluate h (.decimal w d) = some (v,t))
    (got : keyOf v = some k) :
    ∃ x s, t = h ∧ Decimal.Rounded false (w*10+d) 10 x ∧
      v = .primitive (.number x) ∧ k = .string s ∧ NumberText.spelling x = s ∧
      NumericText.toNumber s = some (NumberText.canonical x) := by
  obtain ⟨x,rounded,eq⟩ := unpack ok
  cases eq
  obtain ⟨s,spelled,eq⟩ := unpack got
  cases eq
  exact ⟨x,s,rfl,(Decimal.ofRatio_iff ..).mp rounded,rfl,rfl,
    NumberText.render_iff.mp spelled⟩

/-- A formalized comma expression evaluates the left prefix for its
effects. The sole raw value used for property access is the last one. -/
structure KeyExpr where
  discarded : List Term
  last : Term
  deriving Lean.ToExpr

def ignoreLeft (h : World) : List Term → Option World
  | [] => some h
  | e::es => do
    let (_,t) ← evaluate h e
    ignoreLeft t es

inductive Evaluated : World → List Term → World → Prop where
  | nil : Evaluated h [] h
  | cons (head : evaluate h e = some (v,t)) (rest : Evaluated t es u) :
      Evaluated h (e::es) u

theorem ignoreLeft_iff {h es t} : ignoreLeft h es = some t ↔ Evaluated h es t := by
  induction es generalizing h t with
  | nil =>
    constructor
    · intro ok; cases ok; exact .nil
    · intro ok; cases ok; rfl
  | cons e es ih =>
    constructor
    · intro ok
      obtain ⟨⟨_,u⟩,got,ok⟩ := unpack ok
      exact .cons got (ih.mp ok)
    · intro ok
      cases ok with
      | cons head rest => exact repack head (ih.mpr rest)

def index (h : World) (expr : KeyExpr) : Option (Outcome State V) := do
  let t ← ignoreLeft h expr.discarded
  let (v,u) ← evaluate t expr.last
  pure (.normal v,u)

theorem index_iff {h expr v u} : index h expr = some (.normal v,u) ↔
    ∃ t, Evaluated h expr.discarded t ∧ evaluate t expr.last = some (v,u) := by
  constructor
  · intro ok
    obtain ⟨t,pre,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,last,done⟩ := unpack ok
    cases done
    exact ⟨t,ignoreLeft_iff.mp pre,last⟩
  · rintro ⟨t,pre,last⟩
    exact repack (ignoreLeft_iff.mpr pre) (repack last rfl)

theorem discarded_object (h : World) (es : List Term) (e : Term) :
    index h ⟨.empty::es,e⟩ = index (fresh h []).2 ⟨es,e⟩ ∧
      (fresh h []).2.nodes.length = h.nodes.length + 1 ∧
      keyOf (.object (fresh h []).1) = none := by
  refine ⟨rfl,?_,rfl⟩
  change (h.nodes ++ [_]).length = _
  rw [List.length_append]
  rfl

def write (h : World) (i : ObjectId) (raw v : V) : Option World := do
  let k ← keyOf raw
  guard (k.arrayIndex = none ∧ k ≠ Objects.Assign.lengthKey)
  writeNew h i raw v

theorem writes {h t i raw v} (ok : write h i raw v = some t) :
    ∃ k, keyOf raw = some k ∧ k.arrayIndex = none ∧ k ≠ Objects.Assign.lengthKey ∧
      Objects.Search h i k h.nodes.length none ∧
      ∀ calls, Objects.Set calls h i k v (.object i) h.nodes.length (.normal true,t) := by
  obtain ⟨k,got,ok⟩ := unpack ok
  obtain ⟨_,g,set⟩ := unpack ok
  obtain ⟨_,key,miss,actual⟩ := ChainFlow.assigned set
  rw [got] at key
  cases key
  exact ⟨_,got,(allowed g).1,(allowed g).2,miss,actual⟩

theorem array_compatible {h t i raw v o n w}
    (ok : write h i raw v = some t) (node : h.node i = some o)
    (size : Objects.Arrays.lengthOf o = some (n,w)) :
    ∃ k after, keyOf raw = some k ∧
      Objects.Arrays.writeElement o n w k v = (true,after) ∧
      t = h.setNode i after ∧ Objects.Arrays.lengthOf after = some (n,w) := by
  obtain ⟨k,key,nonIndex,ne,miss,set⟩ := writes ok
  have actual := Objects.set_iff.mp (set (fun _ _ _ _ => (.typeError,h)))
  rw [Objects.set,Objects.search_iff.mp miss] at actual
  change Objects.writeData h k v (.object i) = _ at actual
  rw [Objects.writeData,node] at actual
  dsimp only at actual
  cases replaced : o.replacement k v with
  | none =>
    rw [replaced] at actual
    cases actual
  | some d =>
    rw [replaced] at actual
    cases actual
    have under : Objects.Arrays.eligible n k = false := by
      rw [Objects.Arrays.eligible,nonIndex]
      rfl
    have update := Objects.Arrays.write_existing w under replaced
    exact ⟨k,_,key,update,rfl,by
      rw [Objects.Arrays.lengthOf,Objects.Object.own_put_other o (Ne.symm ne) d]
      exact size⟩

end JsProof.Test262.ChainKey
