import Test262SmStrictReceiverFrames
import ObjectArrayIteratorBody
import ObjectAssignmentProperty

/-!
An exact four-element array literal supplies distinct primitive kinds. Every body receives the next value from the ES2025 array iterator. A successful check must consume the final done result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictPut
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)


open SmStrictReceiver (Store calls initial proto)
open Objects.Iteration

abbrev lex := SmGeneratorSyntax.lex

structure Elements where
  number : Nat
  flag : Bool
  text : Text
  deriving Repr, Lean.ToExpr

def Elements.values (xs : Elements) : List V :=
  [num xs.number,GeneratorMeta.flag xs.flag,.primitive (.text xs.text),.symbol 93]

def elements (ts : Tokens) : Option (Elements × Tokens) := do
  let (a,t) ← numberToken (← take [.word "let",.word "primitives",.eq,.lb] ts)
  let (b,t) ← booleanToken (← take [.comma] t)
  let (c,t) ← textToken (← take [.comma] t)
  let t ← finish (← take [.comma,.word "Symbol",.lp,.rp,.rb] t)
  pure (⟨a,b,c⟩,t)

def name (s : String) (t : Tokens) :=
  take [.word "let",.word s,.eq,.str (ascii s),.semi] t

def loop := take [.word "for",.lp,.word "let",.word "value",.word "of",
  .word "primitives",.rp,.lc]

def same := take [.word "assert",.dot,.word "sameValue",.lp]

def layout : Indexed.Layout := ⟨0,25⟩

def array (p : Elements) := Arrays.build (some layout.array) 4 (p.values.map some)

def start (p : Elements) : Indexed.World Unit :=
  let u := (initial.allocate (Arrays.build (some 0) 0 [])).2
  let (i,h) := u.allocate (array p)
  Indexed.start h i .value

def drain (p : Elements) (body : ArrayBody.Action Unit) :=
  ArrayBody.drain layout body p.values (start p)

def Walk (p : Elements) (body : ArrayBody.Action Unit) (t : Indexed.World Unit) :=
  ArrayBody.Walk layout body p.values (start p) t

theorem consumed {p body t} (ok : drain p body = some t) :
    Walk p body t ∧ t.cursor.source = none :=
  ⟨ArrayBody.drained ok,(ArrayBody.drained ok).exhausted⟩

theorem reached {xs body w z} (walk : ArrayBody.Walk layout (body : ArrayBody.Action Unit) xs w z)
    {v} (item : v ∈ xs) : ∃ j t h, ArrayBody.active t j v ∧ body v t.heap = some h := by
  induction walk with
  | done => cases item
  | next _ active passed _ ih =>
    cases item with
    | head => exact ⟨_,_,_,active,passed⟩
    | tail _ next => exact ih next

def realm : Boxing.Realm Unit := ⟨0,proto,fun u _ _ => u⟩
def expr (v : V) : Objects.Compound.Property.Expression Unit := fun h => some (.normal v,h)

end JsProof.Test262.SmStrictPut
