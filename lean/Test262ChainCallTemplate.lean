import Test262ChainReceiver
import ObjectIntegrityCheck

/-!
ECMA-262 §13.2.8. No-substitution template sites with equal raw and cooked UTF-16 text. Frozen descriptors and identity reuse are proved separately. The closed Script grammars evaluate each site once.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainCall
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
open ChainFlow (Ops Place Link Action load step perform run Runs run_iff)
open ObjectBox (Brand)

namespace Template
open Objects.Integrity (protect Holds protect_holds)
open Objects.Assign (lengthKey indexKey)

def cells (s : Text) :=
  Objects.Arrays.build (some Brand.array.prototype) 1 [some (.primitive (.text s))]

def raw (s : Text) := protect .frozen (cells s)

def cooked (s : Text) (i : ObjectId) :=
  protect .frozen ((cells s).put (key "raw") (.data (.object i) false false false))

def Frozen (s : Text) (o : Object) :=
  Holds .frozen o ∧ o.prototype = some Brand.array.prototype ∧
    o.own lengthKey = some (.data (num 1) false false false) ∧
    o.own (indexKey 0) = some (.data (.primitive (.text s)) false true false)

theorem frozen (s : Text) (i : ObjectId) :
    Frozen s (raw s) ∧ Frozen s (cooked s i) ∧
      (cooked s i).own (key "raw") = some (.data (.object i) false false false) ∧
      (raw s).own (key "raw") = none := by
  exact ⟨⟨protect_holds _ _,rfl,rfl,rfl⟩,⟨protect_holds _ _,rfl,rfl,rfl⟩,rfl,rfl⟩

section
variable {S : Type}

/-- These two arrays are unreachable while their data descriptors are
installed. Reserve the second identity when constructing the first. -/
def allocate (h : Heap S) (s : Text) : ObjectId × Heap S :=
  let (i,t) := h.allocate (cooked s (h.nodes.length+1))
  (i,(t.allocate (raw s)).2)

theorem built (h : Heap S) (s : Text) :
    let (i,t) := allocate h s
    h.node i = none ∧ h.node (i+1) = none ∧
      t.node i = some (cooked s (i+1)) ∧ t.node (i+1) = some (raw s) ∧
      ∀ j o, h.node j = some o → t.node j = some o := by
  let o := cooked s (h.nodes.length+1)
  let w := (h.allocate o).2
  have length : w.nodes.length = h.nodes.length+1 := by
    change (h.nodes ++ [o]).length = _
    rw [List.length_append]
    rfl
  have absent := w.allocate_fresh (raw s)
  have created := w.node_allocate (raw s)
  change w.node w.nodes.length = none at absent
  change (w.allocate _).2.node w.nodes.length = _ at created
  rw [length] at absent created
  refine ⟨h.allocate_fresh o,?_,Heap.allocate_preserves (h.node_allocate o) _,created,?_⟩
  · cases seen : h.node (h.nodes.length+1) with
    | none => rfl
    | some v => exact nomatch absent.symm.trans (Heap.allocate_preserves seen o)
  · exact fun _ _ initial => Heap.allocate_preserves (Heap.allocate_preserves initial o) _

def get (h : Heap S) (s : Text) : Option ObjectId → ObjectId × Heap S
  | none => allocate h s
  | some i => (i,h)

theorem reused (h : Heap S) (s : Text) :
    let (i,t) := get h s none
    get t s (some i) = (i,t) := rfl

end
end Template

namespace Scanner
open Runtime.Lex (Part)

def quoted : List Char → Option (Text × List Char)
  | [] => none
  | '\u0060'::tail => some ([],tail)
  | c::cs => do
    guard (c = ' ' ∨ ('a' ≤ c ∧ c ≤ 'z'))
    let (s,tail) ← quoted cs
    pure (c.toNat::s,tail)

def marker := Lexeme.word "template:"
def regexp := Lexeme.word "/[a-z]/"

def scan (allowRange : Bool) : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,'\u0060'::cs => do
    let (s,t) ← quoted cs
    pure (⟨marker,line⟩::⟨.str s,false⟩::(← scan allowRange n false t))
  | n+1,line,'/'::'['::'a'::'-'::'z'::']'::'/'::cs => do
    guard allowRange
    pure (⟨regexp,line⟩::(← scan allowRange n false cs))
  | n+1,line,c::cs => do
    let (part,t) ← Optional.piece line c cs
    let rest ← scan allowRange n part.after t
    pure (part.emit line rest)

def lex (allowRange : Bool) (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match scan allowRange (cs.length+1) false cs with
  | some ts => .ok ts
  | none => JsProof.reject "optional" "unsupported optional template or invocation token"

def template (ts : Tokens) : Option (Text × Tokens) := do
  textToken (← take [marker] ts)

end Scanner

end JsProof.Test262.ChainCall
