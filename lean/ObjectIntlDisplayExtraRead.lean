import ObjectIntlDisplayExtraInstall
import ObjectIntlDisplayCodeOf

/-!
Specialize the frame theorem to DisplayNames type language. For any callback implementation and continuation the five scheduled [[Get]]s leave the heap unchanged. A direct read of any installed getter would instead call the hook.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DisplayExtra
open Values (Text)
open Options (Getter field expected keys inspect)
open DisplayCode (bag options chosen)

def seed : Getter := ⟨field "type",false,true⟩
def original := seed.before 0
def inputs (xs : List Text) := xs.map Key.string
def prepared (xs : List Text) := populate original 3 (inputs xs)
def valid (xs : List Text) := accepts (keys .display) original 3 (inputs xs)
def memory (xs : List Text) : Heap Unit :=
  ⟨{}::prepared xs::{}::List.replicate xs.length {prototype:=some 0},()⟩

def throwing : Calls Unit := fun _ _ _ h =>
  (.throwValue (.object h.nodes.length),(h.allocate {prototype:=some 2}).2)

variable {xs : List Text} {S A : Type} {o : Object} {i : ObjectId} {h : Heap S}

theorem scheduled (ok : valid xs = true) (node : h.node i = some (prepared xs))
    (root : h.node 0 = some {}) (call : Calls S) {k} (reach : k ∈ keys .display) :
    Get call h i k (.object i) 2 (.normal (expected .display k),h) := by
  have kept := framed ok
  have same := kept.preserved k reach
  have eq : expected .display k = seed.data k := by
    by_cases yes : k = field "type"
    · rw [expected,Getter.data,ite_eq_left (And.intro rfl yes),ite_eq_left (And.intro (show seed.seed = true from rfl) yes)]
    · rw [expected,Getter.data,ite_eq_right (fun h => yes h.2),ite_eq_right (fun h => yes h.2)]
  rw [eq]
  rcases seed.other 0 k with ⟨miss,undef⟩|data
  · rw [undef]
    exact ⟨none,.parent node (same.trans miss) kept.parent (.missing root rfl rfl),.absent⟩
  · exact ⟨_,.own node (same.trans data),.data⟩

theorem unchanged (ok : valid xs = true) (node : h.node i = some (prepared xs))
    (root : h.node 0 = some {}) (call : Calls S) (after : Heap S → Option (Outcome S A))
    {ks : List Key} (covers : ∀ k ∈ ks, k ∈ keys .display) :
    inspect .display call i after ks h = after h := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [inspect,get_iff.mp (scheduled ok node root call (covers k (.head _)))]
    simp only [Option.bind_eq_bind,Option.bind_some,Outcome.bind,guard]
    exact ih (fun item mem => covers item (.tail _ mem))

theorem reached (ok : valid xs = true) {k} (added : k ∈ inputs xs) :
    Get throwing (memory xs) 1 k (.object 1) 2
      (.throwValue (.object (memory xs).nodes.length),((memory xs).allocate {prototype:=some 2}).2) := by
  obtain ⟨i,desc⟩ := (framed ok).own k added
  exact ⟨_,.own (o:=prepared xs) rfl desc,.getter⟩

structure Ready (xs : List Text) : Prop where
  defines : Framed (keys .display) original 3 (inputs xs) (prepared xs)
  chosen : Options.Record.Initialized .display (bag .language) (options .language)
  exact : ∀ {S A : Type} (h : Heap S) i, h.node i = some (prepared xs) →
    h.node 0 = some {} → ∀ call (after : Heap S → Option (Outcome S A)),
      inspect .display call i after (keys .display) h = after h
  contrast : ∀ k ∈ inputs xs, Get throwing (memory xs) 1 k (.object 1) 2
    (.throwValue (.object (memory xs).nodes.length),((memory xs).allocate {prototype:=some 2}).2)

theorem ready (ok : valid xs = true) : Ready xs := by
  refine ⟨framed ok,DisplayCode.chosen _,?_,fun _ hit => reached ok hit⟩
  intro S A h i node root call after
  exact unchanged ok node root call after (fun _ mem => mem)

end JsProof.Objects.Intl.DisplayExtra
