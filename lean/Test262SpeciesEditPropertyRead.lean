import Test262SpeciesEdit
import Test262SpeciesProperty

/-! Dense arrays with a species constructor that installs a complete
data property on its receiver or on a fresh, explicitly returned Array.
The source arguments and the verifyProperty descriptor are parsed as
independent expressions. The shared readers consume all subexpressions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.SpeciesEditProperties
open Objects

abbrev Realm := SpeciesScripts.Realm
abbrev State := SpeciesScripts.State
abbrev V := Objects.Value
abbrev Scalar := SpeciesScripts.Scalar
abbrev Store := SpeciesProperties.Store
abbrev Property := SpeciesProperties.Property
abbrev Constructor := SpeciesProperties.Constructor
abbrev lexAll := AccessorScan.lexAll

structure Program where
  global : Option String
  ctor : Constructor
  source : String
  items : List Scalar
  nested : Bool
  method : SpeciesEdits.Method
  arguments : List SpeciesScripts.Initializer
  result : String
  expected : Property
  deriving Lean.ToExpr, Repr

private def small : Scalar → Bool
  | .constant (.whole false n) => decide (n ≤ ArraySearch.limit)
  | _ => false

private def argument (m : SpeciesEdits.Method) : SpeciesScripts.Initializer → Bool
  | .scalar s => small s
  | .array xs _ => match m with
    | .concat => xs.all small
    | .cut _ => false
  | _ => false

def valid (p : Program) : Bool :=
  let id := JsProof.Test262.Realm.scriptIdentifier
  id p.source && id p.result && p.source != p.result &&
  id p.ctor.argument && !p.ctor.returnedArray.any (fun x => !id x || x == p.ctor.argument) &&
  !p.global.any (fun x => !id x || x == p.source || x == p.result) &&
  p.items.all small && p.arguments.all (argument p.method) &&
  SpeciesProperties.data p.ctor.definition && SpeciesProperties.data p.expected

private def direct (tok : Lex.Token) : Bool :=
  match tok.kind with
  | .word "Math" | .word "Number" | .sign _ => false
  | _ => true

def program (xs : SpeciesScripts.Tokens) : Option Program := do
  let (prior,rest) ← SpeciesProperties.Parser.early xs
  let (.assign true id (.array items nested),rest) ← SpeciesScripts.Parser.statement rest | none
  let (.write (.name ref) k (.record none),rest) ← SpeciesScripts.Parser.statement rest | none
  guard (ref == id && k == ArraySpecies.ctorKey)
  let ((globalName,c),.word "var" :: .word result :: .gt :: rest) ←
    SpeciesProperties.Parser.assignment prior id rest | none
  let (⟨method,.name receiver,false,args⟩,last) ← SpeciesEdits.Parser.call rest | none
  guard (receiver == id)
  let (.verify (.name obj) key expected false,[]) ← DescriptorScripts.Parser.statement last | none
  guard (obj == result)
  return ⟨globalName,c,id,items,nested,method,args,result,⟨key,expected⟩⟩

def parse (ts : Lex.Tokens) : Option Program := do
  guard (ts.all direct)
  let p ← program (ts.map Lex.Token.kind)
  guard (valid p)
  return p

theorem parsed {ts : Lex.Tokens} {p : Program} (ok : parse ts = some p) : valid p = true := by
  obtain ⟨_,_,body⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨q,_,rest⟩ := Assign.bind_some_iff.mp body
  cases closed : valid q with
  | false => rw [closed] at rest; cases rest
  | true => rw [closed] at rest; cases rest; exact closed

theorem literal_checks {p : Program} (ok : valid p = true) :
    SpeciesProperties.data p.ctor.definition = true ∧ SpeciesProperties.data p.expected = true := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨ok.1.2,ok.2⟩

end JsProof.Test262.SpeciesEditProperties
