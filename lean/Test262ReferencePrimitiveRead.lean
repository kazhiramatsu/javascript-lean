import Test262ReferencePrimitiveTrace

/-!
A closed set of four base expressions supplied in order, one in each primitive family. Dynamic code is restricted to one specified read or a validated assignment corresponding to its family. Each assertion consumes its actual expected value and any message text.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferencePrimitive
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor ObjectId Outcome Key)
open Objects
open Values (Number Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AnnexProperty (allowed permit)
open Compound.ArithmeticNumber (sum)
open AsyncFromSync (take textToken numberToken start)
open FunctionNew.Read (Reader)

def lex := AsyncFromSync.lexAll

namespace Read

def makeRealm : Reader Bool
  | ⟨.word "var",_⟩::⟨.word "other",_⟩::t => do
    pure (true,← take [.eq,.word "$262",.dot,.word "createRealm",.lp,.rp,
      .dot,.word "global",.semi] t)
  | t => some (false,t)

def holder (remote : Bool) (f : Family) (t : Tokens) : Option Tokens := do
  let t ← if remote then take [.word "other",.dot] t else some t
  take [.word f.name,.dot,.word "prototype"] t

def base (writing : Bool) : Family → Tokens → Option Tokens
  | .number => take [.number (if writing then 0 else 1)]
  | .string => take [.str []]
  | .boolean => take [.word "true"]
  | .symbol => take [.word "Symbol",.lp,.rp]

def assertion := take [.word "assert",.dot,.word "sameValue",.lp]

def query (remote : Bool) (f : Family) (t : Tokens) : Option Tokens := do
  if remote then
    let t ← base false f (← take [.word "other",.dot,.word "value",.eq] t)
    take [.word "other",.dot,.word "eval",.lp,.str (ascii "value.test262"),.rp]
      (← assertion (← take [.semi] t))
  else take [.dot,.word "test262"] (← base false f (← assertion t))

def read (remote : Bool) (f : Family) : Reader Step := fun t => do
  let t ← take [.dot,.word "test262",.eq] (← holder remote f t)
  let (v,t) ← textToken t
  let t ← query remote f (← take [.semi] t)
  let (w,t) ← textToken (← take [.comma] t)
  pure (⟨f,.read v w⟩,← take [.rp,.semi] t)

def code : Family → String
  | .number => "0..test262 = null;"
  | .string => "\"\".test262 = null;"
  | .boolean => "true.test262 = null;"
  | .symbol => "Symbol().test262 = null;"

def set (f : Family) (t : Tokens) : Option Tokens := do
  take [.dot,.word "test262",.eq,.word "null",.semi] (← base true f t)

def statement (remote : Bool) (f : Family) :=
  if remote then
    take [.word "other",.dot,.word "eval",.lp,.str (ascii (code f)),.rp,.semi]
  else set f

theorem evaluated (f : Family) :
    ∃ ts, lex (code f) = .ok ts ∧ set f ts = some [] :=
  by cases f <;> exact ⟨_,rfl,rfl⟩

theorem queried :
    ∃ ts, lex "value.test262" = .ok ts ∧ take [.word "value",.dot,.word "test262"] ts = some [] :=
  ⟨_,rfl,rfl⟩

def declarations : List Family → Tokens → Option Tokens
  | [],t => take [.word "var",.word "spy",.semi] t
  | f::fs,t => do declarations fs (← take [.word "var",.word f.counter,.eq,.number 0,.semi] t)

def proxy (f : Family) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "spy",.eq,.word "new",.word "Proxy",.lp,.lc,.rc,.comma,.lc,.word "set",
    .colon,.word "function",.lp,.rp,.lc,.word f.counter,.addEq,.number 1,.semi] ts
  take [.word "true",.semi,.rc,.rc,.rp,.semi] (← start "return" t)

def write (remote : Bool) (f : Family) : Reader Step := fun t => do
  let t ← take [.word "Object",.dot,.word "setPrototypeOf",.lp] (← proxy f t)
  let t ← take [.comma,.word "spy",.rp,.semi] (← holder remote f t)
  let t ← assertion (← statement remote f t)
  let (n,t) ← numberToken (← take [.word f.counter,.comma] t)
  let (note,t) ← textToken (← take [.comma] t)
  pure (⟨f,.write n note⟩,← take [.rp,.semi] t)

def readings (remote writing : Bool) : List Family → Reader (List Step)
  | [] => fun t => some ([],t)
  | f::fs => fun t => do
    let (step,t) ← if writing then write remote f t else read remote f t
    let (rest,t) ← readings remote writing fs t
    pure (step::rest,t)

def choose : Reader Bool
  | ⟨.word "var",line⟩::t => do
    pure (true,← declarations families (⟨.word "var",line⟩::t))
  | t => some (false,t)

def script : Reader Program := fun t => do
  let (remote,t) ← makeRealm t
  let (writing,t) ← choose t
  let (xs,t) ← readings remote writing families t
  pure (⟨remote,writing,xs⟩,t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  guard (p.steps.map Step.kind = families)
  pure p

theorem parse_iff :
    parse ts = some p ↔ Read.script ts = some (p,[]) ∧ p.steps.map Step.kind = families := by
  constructor
  · intro ok
    obtain ⟨⟨_,tail⟩,seen,ok⟩ := unpack ok
    cases tail with
    | nil =>
      obtain ⟨_,same,ok⟩ := unpack ok
      cases ok
      exact ⟨seen,allowed same⟩
    | cons => cases ok
  · rintro ⟨seen,same⟩
    exact repack seen (repack (permit same) rfl)

end JsProof.Test262.ReferencePrimitive
