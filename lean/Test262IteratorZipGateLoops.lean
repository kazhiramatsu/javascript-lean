import Test262IteratorZipGateRead

/-!
Compile each pure loop over its literal array to one trial per item.
All source operations preceding or following a loop are also required.
Only type/value distinctions observable by this grammar are retained.
No mutated local state can be read by a later iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
local infixr:65 " +++ " => List.append
open KeyedTable.Read (Reader take datum label word Atom)
open IteratorStream.Read (list)
open IteratorZip.Read (same endCheck func decl thrown body nonLine endObj)
open GeneratorMeta (ascii)

def arguments (keyed : Bool) (args : List KeyedTable.Read.Atom) :=
  operand keyed +++ [.comma] +++ args

def optionArgs (keyed : Bool) (args : List KeyedTable.Read.Atom) :=
  arguments keyed ([.lc] +++ args +++ [.rc])

def options (keyed : Bool) (t : Tokens) : Option (List Trial) := do
  let (valid,t) ← group "validOptions" simple t
  let (invalid,t) ← group "invalidOptions" simple t
  let t ← call keyed (operand keyed) t
  let args := arguments keyed [.word "options"]
  let t ← endLoop (← call keyed args (← loop "options" "validOptions" t))
  let [] ← endLoop (← caught keyed args (← loop "options" "invalidOptions" t)) | none
  let input := Sample.empty keyed
  return [.invoke input .absent .normal] +++ valid.map (fun x => Trial.invoke input (.raw x) .normal)
    +++ invalid.map (fun x => Trial.invoke input (.raw x) .typeError)

def optionMode (s : String) : Field := .data (.primitive (.text (ascii s)))

def padding (keyed : Bool) (t : Tokens) : Option (List Trial) := do
  let (valid,t) ← group "validPadding" simple t
  let (invalid,t) ← group "invalidPadding" simple t
  let mode := [KeyedTable.Read.Atom.word "mode",.colon,.str (ascii "longest")]
  let t ← call keyed (optionArgs keyed mode) t
  let args := optionArgs keyed (mode +++ [.comma,.word "padding"])
  let t ← endLoop (← call keyed args (← loop "padding" "validPadding" t))
  let t ← endLoop (← caught keyed args (← loop "padding" "invalidPadding" t))
  let t ← call keyed (optionArgs keyed [.word "padding"]) (← loop "padding" "invalidPadding" t)
  let t ← call keyed (optionArgs keyed [.word "mode",.colon,.word "undefined",.comma,.word "padding"]) t
  let t ← call keyed (optionArgs keyed [.word "mode",.colon,.str (ascii "shortest"),.comma,.word "padding"]) t
  let t ← call keyed (optionArgs keyed [.word "mode",.colon,.str (ascii "strict"),.comma,.word "padding"]) t
  let [] ← endLoop t | none
  let input := Sample.empty keyed
  let longest := optionMode "longest"
  let ignored := [Field.omitted,.data .missing,optionMode "shortest",optionMode "strict"]
  return [.invoke input (.object longest .omitted) .normal] +++
    valid.map (fun x => Trial.invoke input (.object longest (.data x)) .normal) +++
    invalid.map (fun x => Trial.invoke input (.object longest (.data x)) .typeError) +++
    invalid.flatMap (fun x => ignored.map (fun m => Trial.invoke input (.object m (.data x)) .normal))

def box : Sample → Option Sample
  | .primitive .undef => some (.boxed (ascii "undefined"))
  | .primitive (.text s) => some (.boxed s)
  | _ => none

def badMode (t : Tokens) := do
  let t ← thrownBody (← body "toString" (← take [.lc] (← decl "badMode" t)))
  let t ← thrownBody (← body "valueOf" (← take [.comma] t))
  let t ← take [.comma,.lb,.word "Symbol",.dot,.word "toPrimitive",.rb,.lp,.rp,.lc] t
  take [.semi] (← endObj (← thrownBody t))

def modes (keyed : Bool) (t : Tokens) : Option (List Trial) := do
  let (valid,t) ← group "validModes" simple t
  let (invalid,t) ← group "invalidModes" simple t
  let t ← call keyed (optionArgs keyed []) t
  let args := optionArgs keyed [.word "mode"]
  let t ← endLoop (← call keyed args (← loop "mode" "validModes" t))
  let t ← endLoop (← caught keyed args (← loop "mode" "invalidModes" t))
  let t ← decl "options" (← loop "mode" "invalidModes" t)
  let t ← getter "padding" (← take [.lc,.word "mode",.comma] t)
  let t ← take [.semi] (← endObj t)
  let t ← endLoop (← caught keyed (arguments keyed [.word "options"]) t)
  let t ← decl "options" (← loop "mode" "validModes" t)
  let t ← take [.lc,.word "mode",.colon,.word "new",.word "String",.lp,.word "mode",.rp,.rc,.semi] t
  let t ← endLoop (← caught keyed (arguments keyed [.word "options"]) t)
  let [] ← caught keyed (optionArgs keyed [.word "mode",.colon,.word "badMode"]) (← badMode t) | none
  let boxed ← valid.mapM box
  let input := Sample.empty keyed
  let bad := fun x => Trial.invoke input (.object (.data x) .omitted) .typeError
  return [.invoke input (.object .omitted .omitted) .normal] +++
    valid.map (fun x => Trial.invoke input (.object (.data x) .omitted) .normal) +++ invalid.map bad +++
    invalid.map (fun x => Trial.invoke input (.object (.data x) .raises) .typeError) +++
    boxed.map bad +++ [bad .poison]

def script (keyed : Bool) (t : Tokens) : Option Program := do
  let cases ← metadata keyed t <|> resultHelper keyed t <|> primitiveInput keyed t <|>
    missingIterator keyed t <|> options keyed t <|> padding keyed t <|> modes keyed t
  return ⟨keyed,cases⟩

end Read

def parse (t : Tokens) := Read.script false t <|> Read.script true t
end JsProof.Test262.IteratorZipGate
