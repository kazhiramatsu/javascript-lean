import Test262ArrowBindingsLex

/-!
Closed arrow bodies may refer only to their own parameters. The body reader
distinguishes a leading brace from an object literal. A line break is permitted
after the arrow but rejected between return and its required expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowBindings
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open FunctionReturn (Env fetch initializeNames)
open Objects.Iteration

namespace Read

def atom (p : Params) : Reader Atom
  | ⟨.number n,_⟩::t => some (.natural n,t)
  | ⟨.word x,_⟩::⟨.dot,_⟩::⟨.word "length",_⟩::t => do
    guard (p.bound x)
    pure (.length x,t)
  | ⟨.word x,_⟩::t => do
    guard (p.bound x)
    pure (.name x,t)
  | _ => none

def term (p : Params) : Reader Term
  | ⟨.lb,_⟩::t => do
    let (a,t) ← atom p t
    let (b,t) ← atom p (← take [.comma] t)
    pure (.pair a b,← take [.rb] t)
  | ⟨.lp,_⟩::t => do
    let (a,t) ← atom p (← take [.lc,.word "key",.colon] t)
    pure (.object a,← take [.rc,.rp] t)
  | t => do
    let (a,t) ← atom p t
    match t with
    | ⟨.plus,_⟩::t =>
      let (b,t) ← atom p t
      pure (.binary false a b,t)
    | ⟨.star,_⟩::t =>
      let (b,t) ← atom p t
      pure (.binary true a b,t)
    | _ => pure (.atom a,t)

def close (t : Tokens) : Option Tokens := do
  take [.rc] (← AsyncFromSync.finish t)

def body (p : Params) : Reader Body
  | ⟨.lc,_⟩::⟨.rc,_⟩::t => some (.empty,t)
  | ⟨.lc,_⟩::⟨.word "return",_⟩::t => do
    let (e,t) ← term p (← AsyncFromSync.tight t)
    pure (.give e,← close t)
  | ⟨.lc,_⟩::t => do
    let (e,t) ← term p t
    pure (.discard e,← close t)
  | t => do
    let (e,t) ← term p t
    pure (.concise e,t)

def definition : Reader Definition := fun ts => do
  let (p,t) ← head ts
  let (b,t) ← body p t
  pure (⟨p,b⟩,t)

theorem definition_iff {ts d tail} :
    definition ts = some (d,tail) ↔
    ∃ rest, params ts = some (d.params,⟨.arrow,false⟩::rest) ∧ d.params.valid = true ∧
      body d.params rest = some (d.body,tail) := by
  constructor
  · intro ok
    obtain ⟨⟨p,t⟩,header,more⟩ := unpack ok
    obtain ⟨⟨b,z⟩,code,out⟩ := unpack more
    cases Option.some.inj out
    exact ⟨t,(head_iff.mp header).1,(head_iff.mp header).2,code⟩
  · rintro ⟨t,decl,valid,code⟩
    exact repack (head_iff.mpr ⟨decl,valid⟩) (repack code rfl)

def argument : Reader Argument
  | ⟨.number n,_⟩::t => some (.natural n,t)
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ⟨.lc,_⟩::⟨.rc,_⟩::t => some (.object none,t)
  | ⟨.lc,_⟩::⟨.word "x",_⟩::⟨.colon,_⟩::⟨.number n,_⟩::⟨.rc,_⟩::t =>
    some (.object (some n),t)
  | _ => none

def args : Nat → Reader (List Argument)
  | 0,_ => none
  | n+1,t => do
    let (v,t) ← argument t
    match t with
    | ⟨.comma,_⟩::t =>
      let (vs,t) ← args n t
      pure (v::vs,t)
    | ⟨.rp,_⟩::t => pure ([v],t)
    | _ => none

def inputs : Reader (List Argument)
  | ⟨.lp,_⟩::⟨.rp,_⟩::t => some ([],t)
  | ⟨.lp,_⟩::t => args t.length t
  | _ => none

def call : Reader Call := fun ts => do
  let (vs,t) ← inputs ts
  match t with
  | ⟨.lb,_⟩::⟨.number n,_⟩::⟨.rb,_⟩::t =>
    guard (n < Objects.Arrays.maxLength)
    pure (⟨vs,.index n⟩,t)
  | ⟨.dot,_⟩::⟨.word "key",_⟩::t => pure (⟨vs,.keyField⟩,t)
  | _ => pure (⟨vs,.direct⟩,t)

def assertion := take [.word "assert",.dot,.word "sameValue",.lp]

def expected : Reader Datum := fun ts => do
  let (v,t) ← ValueChoice.Read.data (← take [.comma] ts)
  pure (v,← take [.rp,.semi] t)

def query (name : String) : Reader Query
  | ⟨.word "typeof",_⟩::t => do pure (.typeOf,← take [.word name] t)
  | t => do
    let (q,t) ← call (← take [.word name] t)
    pure (.call q,t)

def probe (name : String) : Reader Probe := fun ts => do
  let (q,t) ← query name (← assertion ts)
  let (e,t) ← expected t
  pure (⟨q,e⟩,t)

def immediate : Reader Immediate := fun ts => do
  let (d,t) ← definition (← take [.lp] (← assertion ts))
  let (q,t) ← call (← take [.rp] t)
  let (e,t) ← expected t
  pure (⟨d,q,e⟩,t)

def many (read : Reader A) : Nat → Reader (List A)
  | 0,_ => none
  | _+1,[] => some ([],[])
  | n+1,ts => do
    let (q,t) ← read ts
    let (qs,t) ← many read n t
    pure (q::qs,t)

/-- With no call, keep only the simple sloppy yield declaration. Its
observable postcondition is the initialized global binding and fresh
function metadata. No comparison is synthesized. -/
def creationOnly : String → Definition → Bool
  | "af",⟨.one "yield",.concise (.atom (.natural 1))⟩ => true
  | _,_ => false

def varName : String → Bool
  | "af" | "empty" | "keyMaker" | "square" | "plusOne" => true
  | _ => false
end Read

def grammar : Reader Program
  | ⟨.word "var",_⟩::⟨.word name,_⟩::⟨.eq,_⟩::ts => do
    guard (Read.varName name)
    let (d,t) ← Read.definition ts
    let t ← take [.semi] t
    let (qs,t) ← Read.many (Read.probe name) (t.length+1) t
    guard (!qs.isEmpty || Read.creationOnly name d)
    pure (.declared name d qs,t)
  | [] => none
  | ts => do
    let (es,t) ← Read.many Read.immediate (ts.length+1) ts
    guard (!es.isEmpty)
    pure (.sequence es,t)

end JsProof.Test262.ArrowBindings
