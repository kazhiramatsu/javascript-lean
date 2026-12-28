import Test262TemplateExpressionsCheck

/-!
The expression grammar is shared between normal cases and callbacks.
Every template and every assertion, including optional string messages,
must be consumed. Only closed function bodies and data members are admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateExpressions
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open StringScripts (World State Member Body invoke call user operations lookup lookup_iff)
open AnnexProperty (allowed permit)

abbrev lex := TemplateValues.lex

namespace Read
open AsyncFromSync (start)
open ArrowBindings.Read (assertion many)

def simple : Reader Datum
  | ⟨.number n,_⟩::t => do
    guard (n ≤ 9007199254740991)
    pure (.number (.ofNat n),t)
  | ⟨.str s,_⟩::t => some (.text s,t)
  | _ => none

def body : Reader Body := fun ts => do
  let t ← take [.lp,.rp,.lc] ts
  match t with
  | ⟨.word "throw",_⟩::_ => do
    let t ← take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc] (← start "throw" t)
    pure (⟨none,.raise⟩,t)
  | _ => do
    let (v,t) ← simple (← start "return" t)
    pure (⟨none,.give (.atom (.datum v))⟩,← take [.semi,.rc] t)

def fields : Nat → Reader (List (Key × Member))
  | 0,_ => none
  | _+1,⟨.rc,_⟩::t => some ([],t)
  | n+1,⟨.word k,_⟩::t => do
    let t ← take [.colon] t
    let (v,t) ← if k = "fn" ∨ k = "toString" then do
        let (b,t) ← body (← take [.word "function"] t)
        pure (Member.method b,t)
      else do
        guard (k = "number" ∨ k = "string")
        let (d,t) ← simple t
        pure (Member.datum d,t)
    match t with
    | ⟨.comma,_⟩::t => do
      let (xs,t) ← fields n t
      pure ((key k,v)::xs,t)
    | _ => do pure ([(key k,v)],← take [.rc] t)
  | _,_ => none

def objectName (x : String) := ["object","plain","custom","obj"].contains x

def bindings : Nat → Reader (List Declaration)
  | 0,_ => none
  | n+1,⟨.word "function",_⟩::t => do
    let (b,t) ← body (← take [.word "fn"] t)
    let (ds,t) ← bindings n t
    pure (.fn b::ds,t)
  | n+1,⟨.word "var",_⟩::⟨.word name,_⟩::t => do
    guard (objectName name)
    let (ms,t) ← fields (t.length+1) (← take [.eq,.lc] t)
    let (ds,t) ← bindings n (← take [.semi] t)
    pure (.object name ms::ds,t)
  | _+1,t => some ([],t)

def property : Reader Text
  | ⟨.dot,_⟩::⟨.word k,_⟩::t => some (ascii k,t)
  | ⟨.lb,_⟩::t => do
    let (k,t) ← textToken t
    pure (k,← take [.rb] t)
  | _ => none

def atom : Reader Atom
  | ⟨.word "function",_⟩::t => do
    let (b,t) ← body t
    pure (.iife b,← take [.lp,.rp] t)
  | ⟨.word "fn",_⟩::t => do pure (.fn,← take [.lp,.rp] t)
  | ⟨.word name,_⟩::t => do
    guard (objectName name)
    match property t with
    | none => pure (.name name,t)
    | some (k,t) => do
      if k = ascii "fn" then
        pure (.field name (.string k) true,← take [.lp,.rp] t)
      else
        guard (k = ascii "number" ∨ k = ascii "string")
        pure (.field name (.string k) false,t)
  | t => do
    let (d,t) ← simple t
    pure (.primitive d,t)

/-- Check every escape before running any expression. In particular, a
throw from a preceding substitution cannot mask malformed nested text. -/
def text (r : Reader A) : Reader (Literal A) := fun ts => do
  let (l,t) ← TemplateValues.Read.literal r ts
  guard (Flow.cook l)
  pure (l,t)

theorem text_sound {r : Reader A} (ok : text r ts = some (l,t)) :
    Flow.cook l = true ∧ ∃ k u, TemplateValues.Read.segment true ts = some ((l.first,k),u) ∧
      TemplateValues.Read.More r k u l.rest t := by
  obtain ⟨⟨_,_⟩,read,ok⟩ := unpack ok
  obtain ⟨_,safe,ok⟩ := unpack ok
  cases ok
  exact ⟨allowed safe,TemplateValues.Read.literal_sound read⟩

def expr : Reader Expr := fun ts => do
  match text atom ts with
  | some (l,t) => pure (.nested l,t)
  | none => do
    let (a,t) ← atom ts
    pure (.atomic a,t)

def probe : Reader Probe := fun ts => do
  match assertion ts with
  | some t => do
    let (l,t) ← text expr t
    let (s,t) ← textToken (← take [.comma] t)
    let t ← match t with
      | ⟨.comma,_⟩::t => do pure (← textToken t).2
      | _ => pure t
    pure (⟨l,some s⟩,← take [.rp,.semi] t)
  | none => do
    let t ← take [.word "assert",.dot,.word "throws",.lp,.word "Test262Error",
      .comma,.word "function",.lp,.rp,.lc] ts
    let (l,t) ← text expr t
    pure (⟨l,none⟩,← take [.semi,.rc,.rp,.semi] t)

def script : Reader Program := fun ts => do
  let (ds,t) ← bindings (ts.length+1) ts
  let (ps,t) ← many probe (t.length+1) t
  pure (⟨ds,ps⟩,t)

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

end JsProof.Test262.TemplateExpressions
