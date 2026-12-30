import ObjectIntlDigitsDefaults
import ObjectIntlOptions

/-!
Ordinary data literals permit a pure projection, including fields
skipped after an early rejection. The actual Get relation only covers
the prefix preceding that rejection. No getter is approximated by the
projection. Every initial prototype slot in this fragment is absent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Digits.Access
open Values (Text Number)
open Options (field ascii)
abbrev Entries := List (String × Value)

def put (o : Object) (kv : String × Value) := o.put (field kv.1) (.fresh kv.2)
def literal (xs : Entries) := xs.foldl put {prototype:=some 0}
def peek (o : Object) (name : String) :=
  match o.own (field name) with
  | some (.data v ..) => v
  | _ => .undef

def Plain (o : Object) := o.prototype = some 0 ∧
  ∀ k, o.own k = none ∨ ∃ v, o.own k = some (.fresh v)

theorem added {o} (good : Plain o) (kv) : Plain (put o kv) := by
  refine ⟨good.1,?_⟩
  intro k
  by_cases eq : k = field kv.1
  · exact .inr ⟨kv.2,eq.symm ▸ (Object.own_put o _ _)⟩
  rw [put,Object.own_put_other _ eq]
  exact good.2 _

theorem plain (xs : Entries) : Plain (literal xs) := by
  have all : ∀ o, Plain o → Plain (xs.foldl put o) := by
    induction xs with
    | nil => exact fun _ yes => yes
    | cons kv xs ih => exact fun _ good => ih _ (added good kv)
  exact all _ ⟨rfl,fun _ => .inl rfl⟩

variable {S : Type} {h : Heap S} {i : ObjectId} {o : Object}

inductive Walk (call : Calls S) (h : Heap S) (i : ObjectId) (o : Object) :
    List String → Prop where
  | done : Walk call h i o []
  | next : Get call h i (field k) (.object i) 2 (.normal (peek o k),h) →
      Walk call h i o rest → Walk call h i o (k::rest)

theorem walk (call : Calls S) (base : h.node 0 = some {}) (node : h.node i = some o)
    (good : Plain o) (keys : List String) : Walk call h i o keys := by
  induction keys with
  | nil => exact .done
  | cons k keys ih =>
    refine .next ?_ ih
    rcases good.2 (field k) with missing|⟨v,own⟩
    · rw [peek,missing]
      exact ⟨none,.parent node missing good.1 (.missing base rfl rfl),.absent⟩
    · rw [peek,own]
      exact ⟨some ⟨i,.fresh v⟩,.own node own,.data⟩

def before := Options.resolve .number ++ ["style","currency","currencyDisplay","currencySign",
  "unit","unitDisplay","notation","minimumIntegerDigits","minimumFractionDigits",
  "maximumFractionDigits","minimumSignificantDigits","maximumSignificantDigits","roundingIncrement"]
def rest := ["roundingMode","roundingPriority","trailingZeroDisplay"]
def finish := ["compactDisplay","useGrouping","signDisplay"]

theorem order : before ++ rest ++ finish = Options.names .number := rfl

def schedule (r : Except Reason Parts) :=
  match r with
  | .error .increment => before
  | .error _ => before ++ rest
  | .ok _ => Options.names .number

theorem initial (r : Except Reason Parts) :
    ∃ tail, schedule r ++ tail = Options.names .number := by
  cases r with
  | ok p => exact ⟨[],List.append_nil _⟩
  | error e =>
    cases e with
    | increment => exact ⟨rest ++ finish,rfl⟩
    | _ => exact ⟨finish,rfl⟩

end JsProof.Objects.Intl.Digits.Access
