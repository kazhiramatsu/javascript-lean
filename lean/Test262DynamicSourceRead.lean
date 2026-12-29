import Test262ModuleDynamic
import Test262DynamicDormantRequest

/-!
Phased imports in the generated Script rejection contexts.
Keep the declaration separate from the string it produces. Only a
read of the unshadowed constant may call its toString method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DynamicSource
open ModuleDynamic
open ModuleAsync.Read (take)

inductive Operand where
  | literal
  | returns (key path : String)
  | raises (key : String) (reason : Values.Text)
  deriving Repr, DecidableEq

def Operand.outer : Operand → Option String
  | .literal => none
  | .returns x _ | .raises x _ => some x

def declaration : Reader Operand
  | ⟨.word "const",_⟩ :: ⟨.word x,_⟩ :: ⟨.eq,_⟩ :: ⟨.lc,_⟩ :: ts => do
    guard (Realm.available x)
    let ⟨.word op,_⟩ :: ⟨.str value,false⟩ :: rest ← take [.word "toString",.lp,.rp,.lc] ts | none
    let tail ← take [.semi,.rc,.rc,.semi] rest
    match op with
    | "return" => return (.returns x (← Modules.Parse.ascii value),tail)
    | "throw" => return (.raises x value,tail)
    | _ => none
  | ts => some (.literal,ts)

def requestWith (keyword : String) (fromArg : Operand) (ts : Tokens) : Option (Argument × Tokens) := do
  let ts ← take [.word "import",.dot,.word keyword,.lp] ts
  match fromArg,ts with
  | .literal,⟨.str units,_⟩ :: ⟨.rp,_⟩ :: t =>
    return (.string (← Modules.Parse.ascii units),t)
  | .returns key path,⟨.word x,_⟩ :: ⟨.rp,_⟩ :: t =>
    guard (x == key)
    return (.string path,t)
  | .raises key reason,⟨.word x,_⟩ :: ⟨.rp,_⟩ :: t =>
    guard (x == key)
    return (.object reason,t)
  | _,_ => none

structure Script where
  operand : Operand
  program : ModuleDynamic.Program
  deriving Repr, DecidableEq

def parseWith (keyword : String) (ts : Tokens) : Option Script := do
  let (operand,t) ← declaration ts
  let (p,t) ← Read.entry ⟨operand.outer,requestWith keyword operand⟩ t
  match t with
  | [] | [⟨.semi,_⟩] => return ⟨operand,p⟩
  | _ => none

def parse := parseWith "source"

def decode (strict : Bool) (source : String) : Option Script := do
  parse (← Runtime.tokenize strict source)

def Reads (strict : Bool) (source : String) (s : Script) : Prop :=
  Negative.Imports.Permitted strict (DynamicDormant.phaseSite "source") ∧
    ∃ ts, Runtime.Lex.Scanned true true (bytes source) ts ∧ parse ts = some s

theorem decoded {strict source s} (h : decode strict source = some s) : Reads strict source s := by
  obtain ⟨ts,scan,read⟩ := Objects.Assign.bind_some_iff.mp h
  exact ⟨⟨rfl,.source,.one .ordinary,.value⟩,ts,Runtime.tokenize_sound scan,read⟩

end JsProof.Test262.DynamicSource
