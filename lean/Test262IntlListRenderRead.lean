import Test262IntlListRenderPrelude

/-!
The profile is selected by the constructor arguments. Read both the transformed array tests and the final independent primitive string case. Keep each expected part field as a separate assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlListRender
open Values Objects


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take Reader)
open Intl.Options (ascii)
open IntlConstruction.Read (assertion)
namespace Read
def profiles : List Profile := [.en,.disjunction,.short,.unit,.narrow,.largo,.corto,.estrecho]

def property (kv : String × String) := [lit kv.1,.colon,lit kv.2,.comma]
def options (site : Profile) : List Lexeme :=
  if site.attrs.isEmpty then []
  else [.comma,.lc] ++ (site.attrs.flatMap property) ++ [.rc]
def introduce (site : Profile) : List Lexeme :=
  [lit site.locale] ++ options site ++ [.rp,.semi]

def candidate : List Profile → Reader Profile
  | [],_ => none
  | p::ps,t => match take (introduce p) t with
    | some tail => some (p,tail)
    | none => candidate ps t

def make : List Lexeme := [.word "const",.word "lf",.eq,.word "new",.word "Intl",.dot,.word "ListFormat",.lp]
def method (m : Method) := [Lexeme.word "lf",.dot,.word m.name]
def check (m : Method) := assertion ++ [.word "typeof"] ++ method m ++ [.comma,lit "function",.comma]
def openLoop := [Lexeme.word "for",.lp,.word "const",.word "f",.word "of",.word "transforms",.rp,.lc]
def selected (m : Method) (ts : Tokens) : Option (Profile × Tokens) := do
  let (site,t) ← candidate profiles (← take make ts)
  let ⟨.str _,_⟩::t ← take (check m) t | none
  return (site,← take ([.rp,.semi] ++ openLoop) t)

def element : Reader Text
  | ⟨.str x,_⟩::ts => some (x,ts)
  | _ => none

def part (ts : Tokens) : Option ((Text × Text) × Tokens) := do
  let (k,t) ← element (← take [.lc,lit "type",.colon] ts)
  let (v,t) ← element (← take [.comma,lit "value",.colon] t)
  return ((k,v),← take [.rc] t)

def vector {A} (read : Reader A) : Nat → List A → Reader (List A)
  | 0,_,_ => none
  | _+1,xs,⟨.rb,_⟩::t => some (xs.reverse,t)
  | n+1,xs,t => do
    let (v,t) ← read t
    match t with
    | ⟨.rb,_⟩::tail => return ((v::xs).reverse,tail)
    | ⟨.comma,_⟩::tail => vector read n (v::xs) tail
    | _ => none

def expected (m : Method) (t : Tokens) : Option (Expected × Tokens) := do
  let t ← take [.rp,.comma] t
  let (v,t) ← match m with
    | .format => do
      let (s,t) ← element t
      pure (Expected.text s,t)
    | .parts => do
      let (xs,t) ← vector part 36 [] (← take [.lb] t)
      pure (Expected.parts xs,t)
  return (v,← take [.rp,.semi] t)

def start (m : Method) := (if m = .parts then [checkParts,.lp] else assertion) ++ method m ++ [.lp]

def rows (m : Method) : Nat → List Trial → Reader (List Trial)
  | 0,_,_ => none
  | _+1,rev,⟨.rc,_⟩::ts => some (rev.reverse,ts)
  | n+1,rev,t => do
    let (items,t) ← vector element 9 [] (← take (start m ++ [.word "f",.lp,.lb]) t)
    let (want,t) ← expected m (← take [.rp] t)
    rows m n (⟨items,want⟩::rev) t
end Read

def parse (ts : Tokens) : Option Program := do
  let (method,t) ← Read.prelude ts
  let (site,t) ← Read.selected method t
  let (trials,t) ← Read.rows method 10 [] t
  let (s,t) ← Read.element (← take (Read.start method) t)
  let (want,[]) ← Read.expected method t | none
  return ⟨site,method,trials,s,want⟩
end JsProof.Test262.IntlListRender
