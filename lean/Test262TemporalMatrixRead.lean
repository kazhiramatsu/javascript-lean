import Test262TemporalMatrixSuffix

/-!
Fragments are separated by original line terminators. A completed date
declaration may therefore use semicolon insertion before the next const.
A semicolon after a terminated declaration denotes an EmptyStatement.
It binds no names and evaluates to an empty normal completion, just like
the preceding declaration. Only those tokens may follow that declaration.
Array holes, trailing expressions and missing row separators are rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrix
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State storedDate Scope)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

open TemporalLex (take Tokens)

def declaration (c : Context) (ts : Tokens) : Option Part := do
  let (x,t) ← TemporalMove.Parser.statement c (ts ++ [⟨.js .semi,true⟩])
  guard (t.all fun tok => (take [.semi] [tok]).isSome)
  match x with
  | .calendar | .options | .date .. => return .declare x
  | _ => none

def read (c : Context) (raw : String) : Option Part := do
  let ts ← Parser.scan (raw.utf8ByteSize+1) false (bytes raw)
  if (take [.rb] ts).isSome then Parser.loops c ts
  else if (take [.lb] ts).isSome then Parser.row (c.p.kind == .yearMonth) ts
  else if (take [.word "const",.word "tests",.eq,.lb] ts).any List.isEmpty then some .start
  else declaration c ts

def collect : List Part → Option (List Row × Message)
  | [.finish msg] => some ([],msg)
  | .row x comma :: xs => do
    let (tail,msg) ← collect xs
    guard (comma || tail.isEmpty)
    return (x::tail,msg)
  | _ => none

def assemble : List Part → Option Program
  | .declare s :: xs => do
    let p ← assemble xs
    return {p with declarations := s :: p.declarations}
  | .start :: xs => do
    let (qs,msg) ← collect xs
    return ⟨[],qs,msg⟩
  | _ => none

def chunks (c : Context) (body : String) : Option (Array (String × Part)) := do
  let mut parts := #[]
  let mut pending := []
  let mut inside := false
  for line in body.splitOn "\n" do
    pending := line :: pending
    let stripped := line.trimAscii
    if inside then
      if !(stripped == "]".toSlice || stripped == "],".toSlice) then continue
    else if !line.contains ';' && !line.contains ')' && !line.contains '[' then continue
    let text := String.intercalate "\n" pending.reverse
    let some x := read c text | continue
    if let .start := x then inside := true
    parts := parts.push (text,x)
    pending := []
  let tail := String.intercalate "\n" pending.reverse
  let .finish msg ← read c tail | none
  return parts.push (tail,.finish msg)

end JsProof.Test262.TemporalMatrix
