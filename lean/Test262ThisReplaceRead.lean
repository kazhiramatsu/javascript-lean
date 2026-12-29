import Test262ThisReplaceRun

/-!
Direct calls use a previously declared f. Wrapping the method call and returning a function from a factory enter distinct scopes. The two short-circuit guards retain the exact position of the equality check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ThisReplace
open GeneratorMeta (key ascii num str flag unpack repack)
open DescriptorScripts (V)
open Objects (Object ObjectId Descriptor Heap)
open JsProof.Objects.Strings
open StringScripts (State World getter)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open ThisForward (Reader)

open AsyncFromSync (take start textToken)
open ThisForward (directive finishIf optionalMessage endFunction)

def part (line : Bool) : Char → Runtime.Input → Option (Runtime.Lex.Part × Runtime.Input)
  | '|','|'::'='::_ => none
  | '|','|'::cs => some (.symbol (.word "||"),cs)
  | c,cs => StringPair.part line c cs

def lex (s : String) : Result Tokens :=
  if (bytes s).contains '\\' then reject "thisReplace" "escaped literal"
  else
    match Numeral.Scanner.Stream.scan part (s.utf8ByteSize+1) false (bytes s) with
    | some ts => .ok ts
    | none => reject "thisReplace" "unsupported replacement token"

def head (ts : Tokens) := do directive (← take [.lp,.rp,.lc] ts)

def callbackBody : Reader (Bool × Text) := fun ts => do
  let (force,t) ← head ts
  let t ← take [.word "x",.eq,.word "this",.semi] t
  let (replacement,t) ← textToken (← start "return" t)
  pure ((force,replacement),← endFunction t)

def declared : Reader (Option (Bool × Text))
  | ⟨.word "function",_⟩::t => do
    let (cb,t) ← callbackBody (← take [.word "f"] t)
    pure (some cb,t)
  | ts => some (none,ts)

def chosen (source : Option (Bool × Text)) : Reader (Route × Text) := fun ts => do
  match source with
  | some (force,s) => do pure ((.named force,s),← take [.word "f"] ts)
  | none => do
    let (mode,t) ← head (← take [.lp,.word "function"] ts)
    let t ← take [.word "function"] (← start "return" t)
    let ((force,s),t) ← callbackBody t
    pure ((.returned mode force,s),← take [.rp,.lp,.rp] (← endFunction t))

abbrev Action := Route × Input

def replace (source : Option (Bool × Text)) : Reader Action := fun ts => do
  let (subject,t) ← textToken ts
  let (search,t) ← textToken (← take [.dot,.word "replace",.lp] t)
  let ((route,r),t) ← chosen source (← take [.comma] t)
  pure ((route,⟨subject,search,r⟩),← take [.rp] t)

def returned (source : Option (Bool × Text)) : Reader Action := fun ts => do
  let (force,t) ← head (← take [.word "function"] ts)
  let ((.named d,a),t) ← replace source (← start "return" t) | none
  pure ((.around d force,a),t)

def wanted : Reader Bool
  | ⟨.word "undefined",_⟩::t => some (true,t)
  | ⟨.word "this",_⟩::t => some (false,t)
  | _ => none

def assertion := take [.word "assert",.dot,.word "sameValue",.lp]
def close (ts : Tokens) := take [.rp,.semi] (optionalMessage ts)

def checked (source : Option (Bool × Text)) : Reader Program := fun ts => do
  let t ← assertion ts
  let ((route,input),t) ← match t with
    | ⟨.word "function",_⟩::_ => do
      let (op,t) ← returned source t
      pure (op,← take [.semi,.rc,.lp,.rp] t)
    | _ => replace source t
  let (s,t) ← textToken (← take [.comma] t)
  let t ← assertion (← close t)
  let (undef,t) ← wanted (← take [.word "x",.comma] t)
  pure (⟨route,input,s,undef,false⟩,← close t)

def branch (source : Option (Bool × Text)) : Reader Program := fun ts => do
  let t ← take [.word "if",.lp,.lp] ts
  let ((route,input),s,t) ← match t with
    | ⟨.bang,_⟩::⟨.lp,_⟩::more => do
      let (op,t) ← returned source more
      let (s,t) ← textToken (← take [.same] t)
      pure (op,s,← take [.semi,.rc,.lp,.rp,.rp] t)
    | _ => do
      let (op,t) ← replace source t
      let (s,t) ← textToken (← take [.word "!=="] t)
      pure (op,s,t)
  let (undef,t) ← wanted (← take [.rp,.word "||",.lp,.word "x",.word "!=="] t)
  pure (⟨route,input,s,undef,true⟩,← finishIf (← take [.rp] t))

def readProgram : Reader Program := fun ts => do
  let (source,t) ← declared (← take [.word "var",.word "x",.eq,.number 3,.semi] ts)
  match t with
  | ⟨.word "if",_⟩::_ => branch source t
  | _ => checked source t

def parse (ts : Tokens) : Option Program := do
  let (p,[]) ← readProgram ts | none
  pure p

theorem consumed (ok : parse ts = some p) : readProgram ts = some (p,[]) := by
  obtain ⟨⟨_,tail⟩,read,done⟩ := unpack ok
  cases tail <;> cases done
  exact read

end JsProof.Test262.ThisReplace
