import Test262ArrowTemplateLex

/-!
Reparse each substituted RegExp literal with the shared class-aware
delimiter scanner. The two source assertions constrain both the slot
contents and the compared strings. No tail is ignored.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowTemplate
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open Objects.RegExpDisplay (Render Original)
open Objects.RegExpContext (Rule)
open RegExpPatternSource (Source literal compile)
open StringScripts (World)
open RegExpTemplate (Frame)
open Compound.ArithmeticNumber (quotient sum)

namespace Read
open ArrowBindings.Read (assertion)

def template : Reader (List Char)
  | ⟨.word mark,_⟩::tail => do
    let '`'::xs := bytes mark | none
    pure (xs,tail)
  | _ => none

def decimal : List Char → Option (Nat × Bool)
  | c::cs => do
    guard ('0' ≤ c ∧ c ≤ '9')
    if cs.isEmpty then pure (c.toNat,false)
    else if cs = ['$','{','"','"','}'] then pure (c.toNat,true) else none
  | _ => none

def divisors : Nat → Reader (List Nat)
  | 0,_ => none
  | n+1,⟨.word "/",_⟩::ts => do
    let (d,t) ← numberToken ts
    let (ds,t) ← divisors n t
    pure (d::ds,t)
  | _+1,t => some ([],t)

def division : Reader Division := fun t => do
  let (xs,t) ← template t
  let (u,b) ← decimal xs
  let (d::ds,t) ← divisors (t.length+1) t | none
  pure (⟨u,b,d,ds⟩,t)

def beginArrow (name : String) (t : Tokens) :=
  take [.word "var",.word name,.eq,.lp,.word "a",.eq] t

def ending (name : String) (add : Bool) (t : Tokens) := do
  let t ← take [.rp] t
  let ⟨.arrow,false⟩::t := t | none
  let t ← take [.word "a"] t
  let t ← if add then take [.plus,.word "b"] t else pure t
  let t ← assertion (← take [.semi] t)
  take [.word name,.lp,.rp,.comma] t

def message (t : Tokens) := do
  let (_,t) ← textToken (← take [.comma] t)
  take [.rp,.semi] t

def maths (name : String) : Reader Arithmetic := fun t => do
  let (a,t) ← division (← beginArrow name t)
  let (b,t) ← match t with
    | ⟨.comma,_⟩::rest => do
      let (b,tail) ← division (← take [.word "b",.eq] rest)
      pure (some b,tail)
    | _ => pure (none,t)
  let (e,t) ← numberToken (← ending name b.isSome t)
  pure (⟨a,b,e⟩,← message t)

def interpolation (p : Original) : List Char → Option Unit
  | '$'::'{'::'/'::xs => do
    let (cs,t) ← RegExpDelimiterScan.body (xs.length+1) false xs
    guard (t = bytes ".source}")
    let source ← literal (String.ofList ('/'::cs ++ ['/']))
    guard (source.pattern = p.pattern ∧ source.flags = p.flags)
  | _ => none

theorem interpolation_sound {p xs} (ok : interpolation p xs = some ()) :
    ∃ cs s, xs = ['$','{','/'] ++ cs ++ '/' :: bytes ".source}" ∧
      literal (String.ofList ('/'::cs ++ ['/'])) = some s ∧
      s.pattern = p.pattern ∧ s.flags = p.flags := by
  unfold interpolation at ok
  split at ok
  · obtain ⟨⟨cs,t⟩,read,ok⟩ := unpack ok
    obtain ⟨_,tail,ok⟩ := unpack ok
    obtain ⟨s,parsed,ok⟩ := unpack ok
    refine ⟨cs,s,?_,parsed,allowed ok⟩
    rw [RegExpDelimiterScan.separated read,allowed tail];rfl
  · cases ok

def sourceCase (name : String) (prefixOne : Bool) (t : Tokens) := do
  let (raw,t) ← template (← beginArrow name t)
  if prefixOne then
    let '$'::'{'::'1'::'}'::xs := raw | none
    interpolation arrow xs
  else interpolation close raw
  let t ← ending name false t
  let (expected,t) ← textToken t
  guard (expected = if prefixOne then 49::arrow.pattern else close.pattern)
  message t

def script : Reader Program := fun t => do
  let (x,t) ← maths "f1" t
  let (y,t) ← maths "f2" t
  let (z,t) ← maths "f3" t
  let (w,t) ← maths "f4" t
  pure (⟨x,y,z,w⟩,← sourceCase "f6" true (← sourceCase "f5" false t))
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

end JsProof.Test262.ArrowTemplate
