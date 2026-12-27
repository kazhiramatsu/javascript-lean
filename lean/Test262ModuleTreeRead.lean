import Test262ModuleTreeTerms

/-!
Read all supplied files under the Module lexical goal. The certificate
tracks the original text and the exact parsed statement list of each file.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleTree
open Values

open Objects
namespace Read

-- Only local import names introduce bindings. Importing a namespace
-- would additionally require the full namespace object operations.
def direct : ModuleLive.Cmd → Bool
  | .request _ .effect => true
  | .request _ (.named _ x) => Realm.available x && x != "using" && x != "async"
  | _ => false

def instructions : Nat → Tokens → Option (ModuleLive.Code × List Instr)
  | _,[] => some ([],[])
  | 0,_ :: _ => none
  | n+1,⟨.word "import",_⟩ :: ts => do
    let (group,t) ← ModuleLive.Parse.imports ts
    guard (group.all direct)
    let (requests,code) ← instructions n t
    return (group ++ requests,code)
  | n+1,ts => do
    let (cmd,t) ← item ts
    let (requests,code) ← instructions n t
    return (requests,cmd :: code)

def decode (name : String) (ts : Tokens) : Option Source := do
  guard (Modules.fileFormat name == some .javascript)
  let (requests,code) ← instructions ts.length ts
  let src : Source := ⟨name,requests,code⟩
  guard (Modules.admissible src.info)
  return src

def file (src : Modules.File) : Option Source := do
  decode src.name (← Modules.tokenizeModule src.source)

def files : List Modules.File → Option Graph
  | [] => some []
  | input :: rest => do
    let first ← file input
    let more ← files rest
    return first :: more

end Read

structure Parsed (input : Modules.File) (src : Source) : Prop where
  format : Modules.fileFormat input.name = some .javascript
  identical : src.name = input.name
  grammar : ∃ ts, Runtime.Lex.Scanned false true (bytes input.source) ts ∧
    Read.instructions ts.length ts = some (src.requests,src.body)
  admissible : Modules.admissible src.info = true

theorem allowed {b : Bool} {u : Unit} (h : (guard b : Option Unit) = some u) : b = true := by
  cases b <;> first | rfl | contradiction

theorem decoded {input src} (ok : Read.file input = some src) : Parsed input src := by
  unfold Read.file at ok
  obtain ⟨ts,lex,checked⟩ := Assign.bind_some_iff.mp ok
  unfold Read.decode at checked
  obtain ⟨_,format,checked⟩ := Assign.bind_some_iff.mp checked
  obtain ⟨⟨requests,code⟩,parsed,checked⟩ := Assign.bind_some_iff.mp checked
  obtain ⟨_,valid,eq⟩ := Assign.bind_some_iff.mp checked
  cases eq
  exact ⟨eq_of_beq (allowed format),rfl,⟨ts,Modules.tokenized lex,parsed⟩,allowed valid⟩

inductive Reads : List Modules.File → Graph → Prop where
  | nil : Reads [] []
  | cons : Parsed f s → Reads fs ss → Reads (f :: fs) (s :: ss)

theorem reads {input graph} (ok : Read.files input = some graph) :
    Reads input graph := by
  induction input generalizing graph with
  | nil => cases ok; exact .nil
  | cons head rest ih =>
    rw [Read.files] at ok
    obtain ⟨src,read,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨tail,rest,eq⟩ := Assign.bind_some_iff.mp ok
    cases eq
    exact .cons (decoded read) (ih rest)

end JsProof.Test262.ModuleTree
