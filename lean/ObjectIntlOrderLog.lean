import ObjectIntlOrderConvert

/-!
The light checker constructs each event fragment independently.
The trace theorem threads one state through the constructor's entire
schedule, deriving exactly that list without replaying Proxy operations
for each closed test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Observer
open Values (Text)

def methodName : Conversion.Hint → Text
  | .string => ascii ".toString"
  | .number => ascii ".valueOf"

def render : Event → Text
  | .read k => ascii "get options." ++ k
  | .getter k hint => ascii "get options." ++ k ++ methodName hint
  | .called k hint => ascii "call options." ++ k ++ methodName hint

def events (b : Bag) (ks : List String) : List Event :=
  ks.flatMap fun k => (after {} k (lookupAt b k)).events

def approved (b : Bag) (s : Service) (ks : List String) :=
  ks.all fun k => valid s k (lookupAt b k)

theorem next_log (st : State) (k : String) (v : Entry) :
    (after st k v).events = st.events ++ (after {} k v).events := by
  cases v <;> simp only [after,converted,add,afterGet,List.append_assoc,List.nil_append] <;> rfl

variable {s : Service} {b : Bag} {ks : List String}

theorem trace (id : SymbolId) (st : State) (ok : approved b s ks = true) :
    ∃ u, Order.Trace s (ops id) ks (realm b st) (.normal (),realm b u) ∧
      u.events = st.events ++ events b ks := by
  induction ks generalizing st with
  | nil => exact ⟨st,.done,(List.append_nil _).symm⟩
  | cons k ks ih =>
    rw [approved,List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨u,tail,log⟩ := ih (after st k (lookupAt b k)) ok.2
    refine ⟨u,.more (observed b st k) (accepted b st id ok.1) tail,?_⟩
    rw [log,next_log,List.append_assoc]
    unfold events
    rw [List.flatMap_cons]

def check (s : Service) (b : Bag) (expected : List Text) :=
  approved b s (names s) && decide ((events b (names s)).map render = expected)

def Observed (s : Service) (b : Bag) (expected : List Text) :=
  ∀ id, ∃ u, Order.Trace s (ops id) (names s) (realm b {}) (.normal (),realm b u) ∧
    u.events.map render = expected

theorem checked {expected} (ok : check s b expected = true) : Observed s b expected := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  intro id
  obtain ⟨u,steps,labels⟩ := trace id {} ok.1
  exact ⟨u,steps,(congrArg (List.map render) labels).trans ok.2⟩

end JsProof.Objects.Intl.Options.Observer
