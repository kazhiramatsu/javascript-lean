import Test262ModuleOverlapSyntax

/-!
Link all seven records. There are three independent calls to import().
Resolve the shared bindings by their actual owner and connect both
writers to the same blocking module. Its only resolution is undefined.
The dependency identities and both push operands come from the graph.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
namespace JsProof.Test262.ModuleOverlap
open Values
open ModuleTraversal (Code)
open ModuleAncestors (Names)

def imports (provider : String) (names : Names) : List Modules.Item :=
  names.map (fun x => .request {name := provider} (.named x x))

def outputs := "logs"::keys

def Body.items : Body → List Modules.Item
  | .setup => outputs.flatMap fun k => [.declaration k .unsupported,.publish k k]
  | .write p deps _ => imports p ["logs"] ++ deps.map (fun dep => .request {name := dep} .effect)
  | .block p => imports p ["pB","pB_start"]
  | .pause _ => []
  | .signal p => imports p ["pE_start"]

def Body.dependencies : Body → Names
  | .setup | .pause _ => []
  | .write p deps _ => p::deps
  | .block p | .signal p => [p]

def Body.source (b : Body) : ModuleTraversal.Source :=
  let pauses := match b with
    | .pause v => [v]
    | .block _ => [.undef]
    | _ => []
  ⟨b.dependencies,pauses⟩

def Program.code (p : Program) : Code :=
  (p.name,⟨[p.root.provider],[]⟩)::p.children.map (fun (k,b) => (k,b.source))

def Program.db (p : Program) : Modules.Table :=
  let main := imports p.root.provider outputs ++
    [Modules.Item.declaration "pA" .unsupported,.declaration "pD" .unsupported]
  (p.name,.valid (Modules.record main)) ::
    p.children.map (fun (k,b) => (k,.valid (Modules.record b.items)))

def Program.requests (p : Program) := [p.name,p.root.left,p.root.middle,p.root.right]

structure Layout where
  gate : String
  signal : String
  first : Text
  second : Text
  value : Datum
  deriving Repr

def layout (p : Program) : Option Layout := do
  let some (.write _ [gate] first) := p.children.lookup p.root.left | none
  let some (.write _ [signal,_] second) := p.children.lookup p.root.right | none
  let some (.pause v) := p.children.lookup p.root.middle | none
  return ⟨gate,signal,first,second,v⟩

def Layout.names (l : Layout) (p : Program) :=
  [p.name,p.root.provider,p.root.left,l.gate,p.root.middle,p.root.right,l.signal]

def Layout.expected (l : Layout) (p : Program) : List (String × Body) :=
  let k := p.root.provider
  [(k,.setup),(p.root.left,.write k [l.gate] l.first),(l.gate,.block k),
   (p.root.middle,.pause l.value),(p.root.right,.write k [l.signal,l.gate] l.second),
   (l.signal,.signal k)]

def valid (p : Program) (l : Layout) :=
  ModuleTraversal.unique (l.names p) &&
    ModuleTraversal.cover (l.names p) (ModuleTraversal.Code.names p.code) &&
    (l.expected p).all (fun (x,b) => decide (p.children.lookup x = some b)) &&
    p.requests.all (fun x => decide (Modules.link p.db x = some .ready)) &&
    outputs.all (fun k => decide (ModuleLive.resolve p.db p.root.provider k =
      some (.found ⟨p.root.provider,k⟩)))

structure Linked (p : Program) (l : Layout) : Prop where
  unique : (l.names p).Nodup
  complete : ModuleTraversal.Covers (l.names p) (ModuleTraversal.Code.names p.code)
  reads : ∀ entry ∈ l.expected p, p.children.lookup entry.1 = some entry.2
  links : ∀ root ∈ p.requests, Modules.Links p.db root .ready
  cells : ∀ k ∈ outputs, Modules.Resolves p.db (.query [] ⟨p.root.provider,k⟩)
    (.found ⟨p.root.provider,k⟩)

theorem linked {p l} (h : valid p l = true) : Linked p l := by
  simp only [valid,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨one,all⟩,code⟩,links⟩,cells⟩ := h
  refine ⟨ModuleTraversal.unique_iff.mp one,ModuleTraversal.covered all,?_,?_,?_⟩
  · rintro ⟨x,b⟩ inside
    exact of_decide_eq_true (ModuleTraversal.every code _ inside)
  · exact fun x inside => Modules.link_sound (of_decide_eq_true (ModuleTraversal.every links x inside))
  · exact fun k inside => Modules.resolve_sound (of_decide_eq_true (ModuleTraversal.every cells k inside))

theorem Linked.shared {p l} (h : Linked p l) :
    p.children.lookup p.root.left = some (.write p.root.provider [l.gate] l.first) ∧
    p.children.lookup p.root.right = some (.write p.root.provider [l.signal,l.gate] l.second) ∧
    p.children.lookup l.gate = some (.block p.root.provider) := by
  exact ⟨h.reads _ (.tail _ (.head _)),h.reads _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
    h.reads _ (.tail _ (.tail _ (.head _)))⟩

end JsProof.Test262.ModuleOverlap
