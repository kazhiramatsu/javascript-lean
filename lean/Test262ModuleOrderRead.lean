import Test262ModuleOrderSyntax

/-!
A graph contains only the supplied sources. The root, both dynamically
loaded entries, their two evaluation signals and their shared capability
provider are parsed under the same lexical goal before linking.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleOrder
open Values

open Objects
open ModuleTree (allowed)

namespace Read
open ModuleAsync.Read (take name)

def create (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← name (← take [.word "export",.word "const"] ts)
  let t ← take [.eq,.word "Promise",.dot,.word "withResolvers",.lp,.rp,.semi] t
  return (x,t)

def body : Tokens → Option Role
  | [] => some .empty
  | t@⟨.word "export",_⟩ :: ts => do
    let (a,ts) ← create (t :: ts)
    let (b,ts) ← create ts
    let (c,[]) ← create ts | none
    return .create [a,b,c]
  | ⟨.word "await",_⟩ :: ts => do
    let (x,ts) ← promise ts
    let [] ← take [.semi] ts | none
    return .waitFor x
  | t@⟨.word "let",_⟩ :: ts => return .main (← main (t :: ts))
  | ts => do
    let (x,t) ← name ts
    let [] ← take [.dot,.word "resolve",.lp,.rp,.semi] t | none
    return .signal x

def instructions : Nat → Tokens → Option (ModuleLive.Code × Role)
  | 0,_ => none
  | n+1,⟨.word "import",_⟩ :: ts => do
    let (group,t) ← ModuleLive.Parse.imports ts
    guard (group.all ModuleTree.Read.direct)
    let (rest,action) ← instructions n t
    return (group ++ rest,action)
  | _+1,ts => do return ([],← body ts)

def file (src : Modules.File) : Option Source := do
  guard (Modules.fileFormat src.name == some .javascript)
  let ts ← Modules.tokenizeModule src.source
  let (requests,action) ← instructions (ts.length+1) ts
  let u : Source := ⟨src.name,requests,action⟩
  guard (Modules.admissible u.info)
  return u

def files : List Modules.File → Option Graph
  | [] => some []
  | input :: rest => do
    let first ← file input
    let more ← files rest
    return first :: more

end Read

structure Parsed (input : Modules.File) (s : Source) : Prop where
  format : Modules.fileFormat input.name = some .javascript
  identical : s.name = input.name
  grammar : ∃ ts, Runtime.Lex.Scanned false true (bytes input.source) ts ∧
    Read.instructions (ts.length+1) ts = some (s.requests,s.body)
  admissible : Modules.admissible s.info = true

theorem decoded {input s} (ok : Read.file input = some s) : Parsed input s := by
  unfold Read.file at ok
  obtain ⟨_,format,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨ts,lex,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨requests,action⟩,parsed,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,valid,eq⟩ := Assign.bind_some_iff.mp ok
  cases eq
  exact ⟨eq_of_beq (allowed format),rfl,⟨ts,Modules.tokenized lex,parsed⟩,allowed valid⟩

inductive Reads : List Modules.File → Graph → Prop where
  | nil : Reads [] []
  | cons : Parsed f s → Reads fs ss → Reads (f :: fs) (s :: ss)

theorem reads {input graph} (ok : Read.files input = some graph) : Reads input graph := by
  induction input generalizing graph with
  | nil => cases ok; exact .nil
  | cons head rest ih =>
    rw [Read.files] at ok
    obtain ⟨src,read,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨ss,more,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    exact .cons (decoded read) (ih more)

end JsProof.Test262.ModuleOrder
