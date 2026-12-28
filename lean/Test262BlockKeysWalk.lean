import Test262ForInScopeCapture
import Test262EditRealm
import Test262FunctionNewRealm
import Test262AnnexPropertyHeap
import Test262FunctionNewRead

/-!
The subject is read-only, disjoint from the new result array. The projection keeps enumerable own properties, nonenumerable array length, the ordinary prototype chain and getter and setter descriptors. No read of an accessor value is needed to enumerate its name.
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

inductive Input where
  | dense (xs : List Nat)
  | record (xs : List (String × Nat))
  | mixed (first second third : Nat)
  deriving Lean.ToExpr

def text (x : Text) : V := .primitive (.text x)

def cell (v : V) : Descriptor := .data v true true true

def ordinary (fields : List (Key × Descriptor)) : Object :=
  {prototype := some 1,properties := fields}

def dense (xs : List Nat) :=
  Arrays.build (some 2) xs.length (xs.map (fun n => some (num n)))

def arrayProto := Arrays.build (some 1) 0 []

def Input.heap : Input → GeneratorMeta.Store
  | .dense xs => ⟨[BlockKeys.dense xs,{},arrayProto],()⟩
  | .record xs =>
    let data := xs.map fun (x,n) => (key x,cell (num n))
    ⟨[ordinary data,{}],()⟩
  | .mixed a b c =>
    let fields : List (Key × Descriptor) := [(key "a",cell (.object 3)),(key "b",cell (num b)),(key "c",cell (.object 4)),
      (key "d",.accessor (some 5) none true true),(key "e",.accessor none (some 6) true true)]
    ⟨[ordinary fields,{},arrayProto,BlockKeys.dense [a],ordinary [(key "v",cell (num c))],
      GeneratorMeta.fn 7 "get d" 0,GeneratorMeta.fn 7 "set e" 1,ordinary []],()⟩

def names (x : Input) : Option (List Text) := do
  let (ks,_) ← Objects.ForIn.run still 24 x.heap (start 0)
  pure ks

def Enumerated (x : Input) (ks : List Text) :=
  Objects.ForIn.run still 24 x.heap (start 0) = some (ks,x.heap) ∧
  Walk still x.heap (start 0) ks x.heap

theorem names_iff {x ks} : names x = some ks ↔ Enumerated x ks := by
  constructor
  · intro ok
    obtain ⟨⟨_,h⟩,ran,ok⟩ := unpack ok
    cases ok
    have walk := Objects.ForIn.sound ran
    cases walk.unchanged
    exact ⟨ran,walk⟩
  · exact fun ok => repack ok.1 rfl

theorem Enumerated.exact {x ks} (e : Enumerated x ks) :
    ks.Nodup ∧ ∀ k, k ∈ ks ↔ Visible x.heap (some 0) k := (e.2.exact 0).2

theorem Enumerated.again {x ks more} (e : Enumerated x ks) (e' : Enumerated x more) :
    ks = more := (e.2.deterministic e'.2).1

theorem accessors (a b c : Nat) :
    let x := Input.mixed a b c
    (x.heap.node 0).bind (fun o => o.own (key "d")) =
      some (.accessor (some 5) none true true) ∧
    (x.heap.node 0).bind (fun o => o.own (key "e")) =
      some (.accessor none (some 6) true true) ∧
    names x = some [ascii "a",ascii "b",ascii "c",ascii "d",ascii "e"] :=
  ⟨rfl,rfl,rfl⟩

end JsProof.Test262.BlockKeys
