import Test262SmGeneratorSyntaxRun

/-!
This reader is selected for a non-strict Script only. A successful execution exercises both compilation goals and the suspended generator. The modeled assertion state preserves every prior node and allocates one fresh object per observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGeneratorSyntax
open Values (Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish numberToken textToken)
open GeneratorMeta (unpack repack)
open Objects
open TryCatch (World)

def cost : Event → Nat
  | .define .. | .objectKey .. => 0
  | .probe .. | .next .. => 1

def total : Program → Nat
  | [] => 0
  | e::es => cost e + total es

def Preserved (h t : World) (n : Nat) :=
  t.nodes.length = h.nodes.length + n ∧ t.extra = h.extra ∧
    ∀ i o, h.node i = some o → t.node i = some o

theorem alloc (h : World) (o : Object) : Preserved h (h.allocate o).2 1 :=
  ⟨by simp only [Heap.allocate,List.length_append,List.length_cons,List.length_nil],
    rfl,fun _ _ seen => Heap.allocate_preserves seen _⟩

theorem Step.effects {e h t} (step : Step e h t) : Preserved h t (cost e) := by
  cases step with
  | define | objectKey => exact ⟨rfl,rfl,fun _ _ seen => seen⟩
  | probe _ checked =>
    obtain ⟨_,_,_,_,rfl⟩ := checked
    exact alloc _ SmCaught.syntaxObject
  | @next line n h t first =>
    obtain ⟨_,_,seen,_⟩ := first
    have same := (Prod.mk.inj (seen.unique (first_exact line n h))).2
    cases same
    exact alloc _ _

theorem Steps.effects {p h t} (seen : Steps p h t) : Preserved h t (total p) := by
  induction seen with
  | done => exact ⟨rfl,rfl,fun _ _ seen => seen⟩
  | step next _ _ ih =>
    obtain ⟨count,stable,nodes⟩ := next.effects
    exact ⟨by rw [ih.1,count,Nat.add_assoc,total], ih.2.1.trans stable,
      fun _ _ ok => ih.2.2 _ _ (nodes _ _ ok)⟩

def isIndirect : Event → Bool | .probe .indirect _ => true | _ => false
def isCtor : Event → Bool | .probe .constructor _ => true | _ => false
def isNext : Event → Bool | .next .. => true | _ => false

def exercised (p : Program) := p.any isCtor && p.any isNext && p.any isIndirect
def approved (p : Program) := exercised p && p.all valid
def Runs (p : Program) :=
  exercised p = true ∧ ∃ t, Steps p HarnessSelf.initial t ∧ Preserved HarnessSelf.initial t (total p)

theorem approved_iff {p : Program} : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,steps_iff SmCaught.initial]
  constructor
  · rintro ⟨k,t,steps⟩;exact ⟨k,t,steps,steps.effects⟩
  · rintro ⟨k,t,steps,_⟩;exact ⟨k,t,steps⟩

def Pass (strict : Bool) (source : String) :=
  strict = false ∧ ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) :
    Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨_,ts,p,spelling,parsed,checked⟩ := ok
  exact ⟨ts,p,spelling,parsed,approved_iff.mpr checked⟩

end JsProof.Test262.SmGeneratorSyntax
