import Test262TemplateValuesRun

/-!
Read every assertion, call, receiver and argument. Callbacks have a
fixed set of non-shadowing names. The line restriction on postfix ++ and
the arrow is enforced even inside comments. The caller must read 1.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateValues
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open Objects.Assign (indexKey lengthKey)
open Objects.Integrity (protect protect_holds Holds)

namespace Read
open ArrowBindings.Read (assertion)
open AsyncFromSync (finish)

def plain : Reader Basic := fun ts => do
  let (v,t) ← simple (← assertion ts)
  let (e,t) ← textToken (← take [.comma] t)
  pure (.simple v e,← take [.rp,.semi] t)

def evaluated : Reader Basic := fun ts => do
  let (s,t) ← textToken (← take [.word "eval",.lp] (← assertion ts))
  let (e,t) ← textToken (← take [.rp,.comma] t)
  pure (.evaluated s e,← take [.rp,.semi] t)

def field (arg : String) (val : Bool) : Reader Field
  | ⟨.word "val",_⟩::t => do
    guard val
    pure (.argument,t)
  | t => do
    let t ← take [.word arg] t
    let (raw,t) ← match t with
      | ⟨.dot,_⟩::t => do pure (true,← take [.word "raw"] t)
      | _ => pure (false,t)
    let (i,t) ← numberToken (← take [.lb] t)
    pure (if raw then .raw i else .cooked i,← take [.rb] t)

def expected : Reader V
  | ⟨.word "undefined",_⟩::t => some (.undef,t)
  | ts => atom ts

def observation (arg : String) (val : Bool) : Reader Observation := fun ts => do
  let (f,t) ← field arg val (← assertion ts)
  let (v,t) ← expected (← take [.comma] t)
  let t ← match t with
    | ⟨.comma,_⟩::rest => do
      let (_,t) ← textToken rest
      pure t
    | _ => pure t
  pure (⟨f,v⟩,← take [.rp,.semi] t)

def assertions (arg : String) (val : Bool) : Nat → Reader (List Observation)
  | 0,_ => none
  | _+1,⟨.rc,_⟩::t => some ([],t)
  | n+1,ts => do
    let (q,t) ← observation arg val ts
    let (qs,t) ← assertions arg val n t
    pure (q::qs,t)

def callback (arg : String) (val : Bool) : Reader Tag := fun t => do
  let (tests,t) ← assertions arg val (t.length+1) t
  guard (!tests.isEmpty)
  let (l,t) ← literal atom (← take [.rp] t)
  pure (⟨l,tests⟩,← finish t)

def arrow : Reader Tag := fun t => do
  let (val,t) ← match ← take [.lp] t with
    | ⟨.lp,_⟩::rest => do
      pure (true,← take [.word "strs",.comma,.word "val",.rp] rest)
    | rest => do pure (false,← take [.word "strs"] rest)
  let ⟨.arrow,false⟩::t := t | none
  callback "strs" val (← take [.lc] t)

def arrows : Reader Program := fun ts => do
  let (tags,t) ← ArrowBindings.Read.many arrow (ts.length+1) ts
  pure (.arrows tags,t)

def argument : Reader String
  | ⟨.word "s",_⟩::t => some ("s",t)
  | ⟨.word "cs",_⟩::t => some ("cs",t)
  | _ => none

def block (c : Counter) : Reader Tag := fun ts => do
  let t ← take [.eq,.number 0,.semi,.lp,.word "function",.lp] ts
  let (arg,t) ← argument t
  let t ← take [.rp,.lc,.word c.name] t
  let ⟨.increment,false⟩::t := t | none
  let (tag,t) ← callback arg false (← take [.semi] t)
  let t ← take [.word c.name,.comma,.number 1,.rp,.semi] (← assertion t)
  pure (tag,t)

def blocks (c : Counter) : Nat → Reader (List Tag)
  | 0,_ => none
  | n+1,⟨.word name,line⟩::rest =>
    if name = c.name then do
      let (b,t) ← block c rest
      let (bs,t) ← blocks c n t
      pure (b::bs,t)
    else some ([],⟨.word name,line⟩::rest)
  | _+1,t => some ([],t)

def counter : Reader Counter
  | ⟨.word "calls",_⟩::t => some (.calls,t)
  | ⟨.word "callCount",_⟩::t => some (.callCount,t)
  | _ => none

def counted : Reader Program := fun ts => do
  let (c,t) ← counter (← take [.word "var"] ts)
  let (first,t) ← match t with
    | ⟨.semi,_⟩::rest => do block c (← take [.word c.name] rest)
    | rest => block c rest
  let (others,t) ← blocks c (t.length+1) t
  let (last,t) ← match t with
    | [] => pure (none,[])
    | _ => do
      let (q,tail) ← plain t
      pure (some q,tail)
  pure (.counted c (first::others) last,t)

def script : Reader Program
  | ⟨.word "var",line⟩::t => counted (⟨.word "var",line⟩::t)
  | ⟨.lp,line⟩::t => arrows (⟨.lp,line⟩::t)
  | t => do
    let (q,t) ← plain t <|> evaluated t
    pure (.basic q,t)
end Read

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script ts | none
  pure p

theorem parse_iff {ts p} : parse ts = some p ↔ Read.script ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,tail⟩,source,ok⟩ := unpack ok
    cases tail with
    | nil => cases ok; exact source
    | cons => cases ok
  · exact fun ok => repack ok rfl

end JsProof.Test262.TemplateValues
