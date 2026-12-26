import Test262ModuleResolve
import Test262ModuleLoad

/-!
ECMA-262 (2025) §16.2.1.7.3 InitializeEnvironment. Check indirect
exports and named imports. A star entry alone imposes no obligation to
resolve every exported name. The closed host has no resolution failure
other than a syntax error. Initialization order between several invalid
modules is deliberately unobservable at this stage.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Modules

def indirect (owner : String) : List Export → List Query
  | [] => []
  | ⟨key, .forward _ _⟩ :: more => ⟨owner, key⟩ :: indirect owner more
  | _ :: more => indirect owner more

def obligations (owner : String) (m : Record) : List Query :=
  indirect owner m.exports ++ m.demands.map (fun d => ⟨d.request.name, d.name⟩)

def demands (db : Table) : List String → Option (List Query)
  | [] => some []
  | name :: names => do
    let m ← fetch db name
    return obligations name m ++ (← demands db names)

inductive Status where
  | ready
  | invalid (name : String) (site : Site)
  | missing (q : Query)
  | ambiguous (q : Query)
  deriving Repr, DecidableEq

def Status.failure : Status → Bool
  | .ready => false
  | _ => true

-- Bounds affect only whether a certificate is found. They cannot
-- justify an absent or ambiguous export.
def check (db : Table) (fuel : Nat) : List Query → Option Status
  | [] => some .ready
  | q :: qs =>
    match resolve db fuel (.query [] q) with
    | none => none
    | some .absent => some (.missing q)
    | some .ambiguous => some (.ambiguous q)
    | some (.found _) => check db fuel qs

inductive Checks (db : Table) : List Query → Status → Prop where
  | done : Checks db [] .ready
  | missing : Resolves db (.query [] q) .absent → Checks db (q :: qs) (.missing q)
  | ambiguous : Resolves db (.query [] q) .ambiguous → Checks db (q :: qs) (.ambiguous q)
  | next : Resolves db (.query [] q) (.found binding) → Checks db qs s → Checks db (q :: qs) s

theorem check_sound {db fuel qs status} (h : check db fuel qs = some status) : Checks db qs status := by
  induction qs with
  | nil => cases h; exact .done
  | cons q qs ih =>
    rw [check] at h
    cases seen : resolve db fuel (.query [] q) with
    | none => rw [seen] at h; cases h
    | some r =>
      rw [seen] at h
      cases r with
      | absent => cases h; exact .missing (resolve_sound seen)
      | ambiguous => cases h; exact .ambiguous (resolve_sound seen)
      | found b => exact .next (resolve_sound seen) (ih h)

theorem Checks.unique {db qs a b} (ha : Checks db qs a) (hb : Checks db qs b) : a = b := by
  induction ha with
  | done => cases hb; rfl
  | missing left =>
    cases hb with
    | missing => rfl
    | ambiguous right | next right _ => cases left.unique right
  | ambiguous left =>
    cases hb with
    | ambiguous => rfl
    | missing right | next right _ => cases left.unique right
  | next left _ ih =>
    cases hb with
    | missing right | ambiguous right => cases left.unique right
    | next _ tail => exact ih tail

theorem Checks.satisfied {db qs} (h : Checks db qs .ready) {q} (mem : q ∈ qs) :
    ∃ b, Resolves db (.query [] q) (.found b) := by
  generalize eq : Status.ready = result at h
  induction h with
  | done => cases mem
  | missing | ambiguous => cases eq
  | next first _ ih =>
    cases mem with
    | head => exact ⟨_, first⟩
    | tail _ found => exact ih found eq

def link (db : Table) (name : String) : Option Status :=
  match fetch db name with
  | none => none
  | some _ =>
    match load db (loadBudget db) [] [name] with
    | none => none
    | some (.failed owner site) => some (.invalid owner site)
    | some (.ready seen) =>
      match demands db seen with
      | none => none
      | some qs => check db ((loadBudget db + 1)^2) qs

inductive Links (db : Table) (entry : String) : Status → Prop where
  | dependency : fetch db entry = some root → Loads db [] [entry] (.failed owner site) →
      Links db entry (.invalid owner site)
  | validate : fetch db entry = some root → Loads db [] [entry] (.ready seen) →
      demands db seen = some qs → Checks db qs status → Links db entry status

theorem link_sound {db entry status} (h : link db entry = some status) : Links db entry status := by
  rw [link] at h
  cases root : fetch db entry with
  | none => rw [root] at h; cases h
  | some m =>
    rw [root] at h
    cases graph : load db (loadBudget db) [] [entry] with
    | none => rw [graph] at h; cases h
    | some value =>
      rw [graph] at h
      cases value with
      | failed name site => cases h; exact .dependency root (load_sound graph)
      | ready seen =>
        cases all : demands db seen with
        | none => simp only [all, reduceCtorEq] at h
        | some qs =>
          simp only [all] at h
          exact .validate root (load_sound graph) all (check_sound h)

theorem Links.unique {db name a b} (ha : Links db name a) (hb : Links db name b) : a = b := by
  cases ha with
  | dependency _ left =>
    cases hb with
    | dependency _ right => cases left.unique right; rfl
    | validate _ right _ _ => cases left.unique right
  | validate _ left xs first =>
    cases hb with
    | dependency _ right => cases left.unique right
    | validate _ right ys second =>
      cases left.unique right
      cases Option.some.inj (xs.symm.trans ys)
      exact first.unique second

theorem Links.entry_parsed {db name result} (h : Links db name result) : ∃ m, fetch db name = some m := by
  cases h with
  | dependency root _ | validate root _ _ _ => exact ⟨_, root⟩

theorem Links.failure_excludes_ready {db name result} (h : Links db name result)
    (failure : result.failure = true) : ¬ Links db name .ready := by
  intro valid
  cases h.unique valid
  cases failure

end JsProof.Test262.Modules
