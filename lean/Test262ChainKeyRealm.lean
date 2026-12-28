import Test262ChainKeyStep

/-!
Pristine arrays, data descriptors and explicit lexical bindings. Arithmetic uses the shared binary64 operations for index addition, method multiplication and the arrow body.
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

def array (h : World) (a b : Nat) :=
  h.allocate (Objects.Arrays.build (some 2) 2 [some (num a),some (num b)])

def start (h : World) (a b : Nat) : World :=
  let (i,t) := array h a b
  put t "arr" (.object i)

def literal (h : World) (fields : List (String × V)) : World :=
  let (obj,t) := fresh h fields
  put t "obj" (.object obj)

def assign (h : World) (target : String) (expr : Term) (v : V) : Option World := do
  let .object i ← fetch h target | none
  let (raw,t) ← evaluate h expr
  write t i raw v

theorem assigned {h target expr v t} (ok : assign h target expr v = some t) :
    ∃ i raw u k, fetch h target = some (.object i) ∧
      evaluate h expr = some (raw,u) ∧ keyOf raw = some k ∧
      k.arrayIndex = none ∧ k ≠ Objects.Assign.lengthKey ∧
      ∀ calls, Objects.Set calls u i k v (.object i) u.nodes.length (.normal true,t) := by
  obtain ⟨b,base,ok⟩ := unpack ok
  cases b with
  | object i =>
    obtain ⟨⟨_,_⟩,eval,ok⟩ := unpack ok
    obtain ⟨_,key,nonIndex,notLength,_,update⟩ := writes ok
    exact ⟨i,_,_,_,base,eval,key,nonIndex,notLength,update⟩
  | _ => cases ok

structure Named where
  a : Text
  undefined : Nat
  dollar : Nat
  nan : Nat
  nil : Nat
  x : Nat
  truth : Nat
  deriving Lean.ToExpr

def Named.fields (obj : Named) : List (String × V) :=
  [("a",.primitive (.text obj.a)),("undefined",num obj.undefined),("$",num obj.dollar),
   ("NaN",num obj.nan),("null",num obj.nil),("x",num obj.x),("true",num obj.truth)]

inductive Setup where
  | escaped (a b : Nat) (value : Text)
  | computed (a b : Nat) (truth : Text) (w d : Nat) (decimal : Text) (obj : Named)
  | mixed (a b : Nat) (text : Text) (value factor left right i : Nat)
  deriving Lean.ToExpr

/-- The lexical dollar binding denotes "x". No lookup through arbitrary
user text is admitted. The synthetic references #c and #factor store
method metadata only and cannot occur in a source IdentifierName. -/
def prepare : Setup → Option World
  | .escaped a b s => some (literal (start initial a b) [("a",.primitive (.text s))])
  | .computed a b s w d v obj => do
    let h := start (put initial "$" (str "x")) a b
    let t ← assign h "arr" (.lit (.text (ascii "true"))) (.primitive (.text s))
    let t ← assign t "arr" (.decimal w d) (.primitive (.text v))
    pure (literal t obj.fields)
  | .mixed a b s value factor left right i =>
    let (inner,h) := fresh (start initial a b) [("val",num value)]
    let (c,h) := h.allocate (GeneratorMeta.fn 1 "c" 1)
    let (arr,h) := array h left right
    let t := literal h [("a",.primitive (.text s)),("b",.object inner),("c",.object c),
      ("arr",.object arr)]
    some (put (put (put t "#c" (.object c)) "#factor" (num factor)) "i" (num i))

def declareArrow (h : World) :=
  let (i,t) := h.allocate (GeneratorMeta.fn 1 "fn" 2)
  put t "fn" (.object i)

def numberResult (h : World) (computed : Option Number) : Option (Outcome State V) := do
  pure (.normal (.primitive (.number (← computed))),h)

def invoke (h : World) (f receiver : V) (args : List V) : Option (Outcome State V) := do
  let .object i := f | some (.typeError,h)
  let t := record h (.call i receiver args)
  match args with
  | [.primitive (.number n),.primitive (.number m)] => do
    guard (fetch h "fn" = some f)
    numberResult t (Compound.ArithmeticNumber.sum n m)
  | [.primitive (.number arg)] => do
    guard (fetch h "#c" = some f)
    let .primitive (.number factor) ← fetch h "#factor" | none
    numberResult t (Compound.ArithmeticNumber.product arg factor)
  | _ => none

abbrev Part := Link KeyExpr (List Nat)

def ops : Ops State KeyExpr (List Nat) :=
  ⟨data,index,(fun h ns => some (.normal (ns.map num),h)),invoke⟩

theorem arrow_call {h : World} {i : ObjectId} (defined : fetch h "fn" = some (.object i))
    (n m : Nat) :
    run ops h (.value (.object i)) [.next true (.apply [n,m])] =
      numberResult (record h (.call i .undef [num n,num m]))
        (Compound.ArithmeticNumber.sum (.ofNat n) (.ofNat m)) := by
  change chain (chain (invoke h (.object i) .undef [num n,num m]) _) _ = _
  dsimp only [num,invoke]
  rw [permit defined]
  cases Compound.ArithmeticNumber.sum (.ofNat n) (.ofNat m) <;> rfl

theorem multiply_method {h : World} {i : ObjectId} {receiver : V} {factor : Number}
    (defined : fetch h "#c" = some (.object i))
    (bound : fetch h "#factor" = some (.primitive (.number factor))) (n : Nat) :
    invoke h (.object i) receiver [num n] =
      numberResult (record h (.call i receiver [num n]))
        (Compound.ArithmeticNumber.product (.ofNat n) factor) := by
  dsimp only [num,invoke]
  rw [permit defined]
  dsimp only [Option.bind_eq_bind,Bind.bind,Option.bind]
  rw [bound]

end JsProof.Test262.ChainKey
