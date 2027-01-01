import FlowSource

/-!
A closed set of strict modules. The only imports are named bindings from
explicitly supplied sibling files. All top-level values are immutable
functions, so their identities can be installed for the whole graph
before any body runs, including in a cycle.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Graph
open Reader

structure File where
  name : String
  source : String
  deriving Lean.ToExpr, Repr

structure Import where
  target : String
  exported : String
  binding : String
  deriving Lean.ToExpr, Repr

structure UnitSource where
  name : String
  imports : List Import
  functions : Module
  deriving Lean.ToExpr, Repr

def fileName (x : String) : Bool :=
  match (bytes x).reverse with
  | 's' :: 'j' :: '.' :: c :: cs | 's' :: 'j' :: 'm' :: '.' :: c :: cs =>
    (c :: cs).all (fun ch => idPart ch || ch == '.' || ch == '-')
  | _ => false

private def specifier (s : Values.Text) : Option String := do
  let 46 :: 47 :: base := s | none
  if !base.all (· < 128) then none else
    let path := String.ofList (base.map Char.ofNat)
    if fileName path then some path else none

private def names : Nat → Read (List (String × String))
  | 0, ts => failAt ts "import list limit"
  | k+1, ⟨.word x,_,_⟩ :: ts => do
    let (y,tail) := match ts with
      | ⟨.word "as",_,_⟩ :: ⟨.word y,_,_⟩ :: rest => (y,rest)
      | _ => (x,ts)
    match tail with
    | ⟨.rc,_,_⟩ :: rest | ⟨.comma,_,_⟩ :: ⟨.rc,_,_⟩ :: rest =>
      return ([(x,y)],rest)
    | ⟨.comma,_,_⟩ :: more =>
      let (ps,rest) ← names k more
      return ((x,y) :: ps,rest)
    | _ => failAt tail "expected ',' or '}' after an import"
  | _+1, ts => failAt ts "expected a named import"

private def imports : Nat → Read (List Import)
  | 0, ts => failAt ts "import declaration limit"
  | k+1, ⟨.word "import",_,_⟩ :: ts => do
    let (pairs,tail) ← names (k+1) (← expect .lc "expected '{' after import" ts)
    let ⟨.word "from",_,_⟩ :: ⟨.str path,_,_⟩ :: tail := tail
      | failAt tail "expected from and a module specifier"
    let some target := specifier path
      | failAt tail "expected './name.mjs' or './name.js'"
    let rest ← match tail with
      | ⟨.semi,_,_⟩ :: more => pure more
      | [] => pure []
      | t :: _ => if t.line then pure tail else failAt tail "expected an import terminator"
    let (other,rest) ← imports k rest
    return (pairs.map (fun (x,y) => ⟨target,x,y⟩) ++ other,rest)
  | _+1, ts => .ok ([],ts)

def read (file : File) : Result UnitSource := do
  if !fileName file.name then reject "flow-path" "invalid graph file name"
  let tokens ← lex file.source
  let (bindings,tail) ← imports (tokens.length + 1) tokens
  let m ← readModule tail
  Scope.checkWith (bindings.map Import.binding) (tokens.length + 1) m
  return ⟨file.name,bindings,m⟩

def readAll : List File → Result (List UnitSource)
  | [] => .ok []
  | f :: rest => do
    let unit ← read f
    let tail ← readAll rest
    return unit :: tail

/-- Evidence for every supplied file, in order, including private declarations. -/
inductive Parsed : List File → List UnitSource → Prop where
  | nil : Parsed [] []
  | cons : read f = .ok u → Parsed files units → Parsed (f :: files) (u :: units)

theorem read_exact {files units} : readAll files = .ok units ↔ Parsed files units := by
  induction files generalizing units with
  | nil =>
    constructor
    · intro h
      cases h
      exact .nil
    · intro h
      cases h
      rfl
  | cons f fs ih =>
    constructor
    · intro h
      simp only [readAll] at h
      cases item : read f with
      | error e => rw [item] at h; cases h
      | ok u =>
        rw [item] at h
        cases more : readAll fs with
        | error e => rw [more] at h; cases h
        | ok us =>
          rw [more] at h
          cases h
          exact .cons item (ih.mp more)
    · intro h
      cases h with
      | cons item more =>
        rw [readAll,item,ih.mpr more]
        rfl

end JsProof.Flow.Graph
