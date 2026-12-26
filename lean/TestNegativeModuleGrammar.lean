import TestNegativeScopes
import TextValue

/-!
ECMAScript modules have a distinct lexical goal. No strict-mode prefix is
prepended to module input. The name table below models the static checks in
ECMA-262 (2025) §§16.2.1, 16.2.2 and 16.2.3, independently of host linking.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.ModuleErrors

open JsProof.Values
local instance (priority := high) : BEq String := ⟨fun a b => decide (a = b)⟩

abbrev SymbolName := List Nat
abbrev NameList := List SymbolName

/-- The unquoted identifier reader admits only ASCII scalar values. -/
def spelling (s : String) : SymbolName := s.toByteArray.data.toList.map UInt8.toNat

abbrev Single (x : Nat) : Prop := x < 0xD800 ∨ (0xE000 ≤ x ∧ x < 0x10000)

inductive WellFormed : SymbolName → Prop where
  | empty : WellFormed []
  | single : Single x → WellFormed xs → WellFormed (x :: xs)
  | pair : Text.SurrogatePair x y → WellFormed xs → WellFormed (x :: y :: xs)

def wellFormed : SymbolName → Bool
  | [] => true
  | x :: xs =>
    if Single x then wellFormed xs
    else match xs with
      | [] => false
      | y :: tail => if Text.SurrogatePair x y then wellFormed tail else false

theorem wellFormed_cons (x : Nat) (xs : SymbolName) :
    wellFormed (x :: xs) =
      if Single x then wellFormed xs
      else match xs with
        | [] => false
        | y :: tail => if Text.SurrogatePair x y then wellFormed tail else false := by
  cases xs <;> rfl

theorem wellFormed_sound : ∀ {xs}, wellFormed xs = true → WellFormed xs
  | [], _ => .empty
  | x :: xs, h => by
    rw [wellFormed_cons] at h
    by_cases scalar : Single x
    · rw [ite_eq_left scalar] at h
      exact .single scalar (wellFormed_sound h)
    · rw [ite_eq_right scalar] at h
      cases xs with
      | nil => cases h
      | cons y tail =>
        change (if Text.SurrogatePair x y then wellFormed tail else false) = true at h
        by_cases pair : Text.SurrogatePair x y
        · rw [ite_eq_left pair] at h
          exact .pair pair (wellFormed_sound h)
        · rw [ite_eq_right pair] at h; cases h

theorem WellFormed.checked {xs} (h : WellFormed xs) : wellFormed xs = true := by
  induction h with
  | empty => rfl
  | single scalar _ ih => rw [wellFormed_cons, ite_eq_left scalar]; exact ih
  | @pair x y xs pair _ ih =>
    have notSingle : ¬ Single x := by
      intro single
      rcases single with small | large
      · exact Nat.not_le.mpr small pair.1
      · exact Nat.not_le.mpr (Nat.lt_trans pair.2.1 (by decide : 0xDC00 < 0xE000)) large.1
    rw [wellFormed_cons, ite_eq_right notSingle]
    change (if Text.SurrogatePair x y then wellFormed xs else false) = true
    rw [ite_eq_left pair]; exact ih

theorem wellFormed_iff {xs} : wellFormed xs = true ↔ WellFormed xs :=
  ⟨wellFormed_sound, WellFormed.checked⟩

def occurs (w : SymbolName) : NameList → Bool
  | [] => false
  | x :: xs => if w = x then true else occurs w xs

theorem occurs_iff {w xs} : occurs w xs = true ↔ w ∈ xs := by
  induction xs with
  | nil => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | cons x xs ih =>
    rw [occurs]
    by_cases eq : w = x
    · cases eq
      rw [ite_eq_left rfl]
      exact ⟨fun _ => .head _, fun _ => rfl⟩
    · rw [ite_eq_right eq]
      constructor
      · intro yes; exact .tail _ (ih.mp yes)
      · intro found
        cases found with
        | head => exact False.elim (eq rfl)
        | tail _ mem => exact ih.mpr mem

theorem absent_iff {w xs} : (!occurs w xs) = true ↔ w ∉ xs := by
  cases seen : occurs w xs with
  | true =>
    exact ⟨fun h => (nomatch h), fun no => False.elim (no (occurs_iff.mp seen))⟩
  | false =>
    constructor
    · intro _ mem
      rw [occurs_iff.mpr mem] at seen
      cases seen
    · intro _; rfl

def distinct : NameList → Bool
  | [] => true
  | w :: xs => !occurs w xs && distinct xs

theorem distinct_iff {xs} : distinct xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
  | cons x xs ih =>
    rw [distinct, Bool.and_eq_true, absent_iff, ih, List.nodup_cons]

theorem all_iff {xs : List α} {p : α → Bool} :
    xs.all p = true ↔ ∀ x, x ∈ xs → p x = true := by
  induction xs with
  | nil => exact ⟨fun _ _ m => (nomatch m), fun _ => rfl⟩
  | cons x xs ih =>
    change (p x && xs.all p) = true ↔ _
    rw [Bool.and_eq_true]
    constructor
    · rintro ⟨head, tail⟩ y mem
      cases mem with
      | head => exact head
      | tail _ known => exact ih.mp tail y known
    · intro h
      exact ⟨h x (.head _), ih.mpr fun y mem => h y (.tail _ mem)⟩

structure Index where
  lexical : NameList := []
  variables : NameList := []
  exported : NameList := []
  localReads : NameList := []
  deriving Repr

def Index.merge (x y : Index) : Index :=
  ⟨x.lexical ++ y.lexical, x.variables ++ y.variables, x.exported ++ y.exported,
    x.localReads ++ y.localReads⟩

/-- Module functions and imported bindings are lexical. Exported names are
    distinct even when their local targets are identical. Only local export
    clauses require a binding in the complete module declaration list. -/
structure Index.Valid (i : Index) : Prop where
  lexical : i.lexical.Nodup
  variables : ∀ w, w ∈ i.lexical → w ∉ i.variables
  exported : i.exported.Nodup
  declared : ∀ w, w ∈ i.localReads → w ∈ i.lexical ++ i.variables

def Index.valid (i : Index) : Bool :=
  distinct i.lexical && i.lexical.all (fun n => !occurs n i.variables) &&
  distinct i.exported && i.localReads.all (fun n => occurs n (i.lexical ++ i.variables))

theorem index_iff {i} : Index.valid i = true ↔ Index.Valid i := by
  unfold Index.valid
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, distinct_iff, distinct_iff]
  constructor
  · rintro ⟨⟨⟨lex, vars⟩, pubs⟩, reads⟩
    exact ⟨lex, fun w mem => absent_iff.mp (all_iff.mp vars w mem), pubs,
      fun w mem => occurs_iff.mp (all_iff.mp reads w mem)⟩
  · intro ok
    exact ⟨⟨⟨ok.lexical, all_iff.mpr fun w mem => absent_iff.mpr (ok.variables w mem)⟩,
      ok.exported⟩, all_iff.mpr fun w mem => occurs_iff.mpr (ok.declared w mem)⟩

theorem duplicate_export {left right name}
    (a : name ∈ Index.exported left) (b : name ∈ Index.exported right) :
    ¬ (left.merge right).Valid := by
  intro ok
  have unique : (left.exported ++ right.exported).Nodup := ok.exported
  have noRepeat : ∀ {xs ys : NameList}, (xs ++ ys).Nodup → name ∈ xs → name ∈ ys → False := by
    intro xs ys nodup found later
    induction found with
    | head => exact (List.nodup_cons.mp nodup).1 (List.mem_append_right _ later)
    | tail _ _ ih => exact ih (List.nodup_cons.mp nodup).2
  exact noRepeat unique a b

inductive Position where
  | module | block | function | method | arrow | loop | conditional | labelled | switchCase | handler
  deriving Repr

inductive ImportOrExport where
  | importing | exporting | dynamicImport | importMeta
  deriving Repr

inductive Positioned : Position → ImportOrExport → Prop where
  | top : Positioned .module d
  | dynamicImport : Positioned p .dynamicImport
  | importMeta : Positioned p .importMeta

def positioned : Position → ImportOrExport → Bool
  | .module, _ | _, .dynamicImport | _, .importMeta => true
  | _, _ => false

theorem positioned_iff {p k} : positioned p k = true ↔ Positioned p k := by
  constructor
  · intro h
    cases p <;> cases k <;> first | constructor! | cases h
  · intro h
    cases h with
    | top => rfl
    | @dynamicImport p | @importMeta p => cases p <;> rfl

inductive Target where
  | reference | member | importMeta | awaited | number
  | grouped (child : Target)
  deriving Repr

inductive Writable : Target → Prop where
  | reference : Writable .reference
  | member : Writable .member
  | grouped : Writable t → Writable (.grouped t)

def writable : Target → Bool
  | .reference | .member => true
  | .grouped t => writable t
  | _ => false

theorem writable_iff {t} : writable t = true ↔ Writable t := by
  constructor
  · induction t with
    | grouped _ ih => exact fun h => .grouped (ih h)
    | _ => intro h; first | constructor | cases h
  · intro h
    induction h with
    | grouped _ ih => exact ih
    | _ => rfl

inductive Context where
  | module | function | asynchronous | fieldInitializer
  deriving Repr

inductive Form where
  | ordinary | returning | superKeyword | newTarget | awaitExpr (operand : Bool)
  | question | htmlOpen | htmlClose
  deriving Repr

inductive Available : Context → Form → Prop where
  | ordinary : Available c .ordinary
  | returning : Available .function .returning
  | asyncReturn : Available .asynchronous .returning
  | target : Available .function .newTarget
  | asyncTarget : Available .asynchronous .newTarget
  | awaiting : Available .module (.awaitExpr true)
  | asyncAwait : Available .asynchronous (.awaitExpr true)

def available : Context → Form → Bool
  | _, .ordinary | .function, .returning | .asynchronous, .returning
  | .function, .newTarget | .asynchronous, .newTarget
  | .module, .awaitExpr true | .asynchronous, .awaitExpr true => true
  | _, _ => false

inductive DefaultForm where
  | hoistable | classDecl | assignment | variable | lexical | commaList | immediateCall
  deriving Repr

inductive DefaultProduction : DefaultForm → Prop where
  | hoistable : DefaultProduction .hoistable
  | classDecl : DefaultProduction .classDecl
  | assignment : DefaultProduction .assignment

def defaultOk : DefaultForm → Bool
  | .hoistable | .classDecl | .assignment => true
  | _ => false

inductive Phase where
  | normal | deferred | source
  deriving Repr

inductive Observation where
  | names (i : Index)
  | attributeKeys (keys : NameList)
  | exportName (s : SymbolName)
  | localExport (isIdentifier : Bool)
  | identifier (req : Names.Requirement)
  | keyword (actual : Names.Spelled) (expected : String)
  | placement (position : Position) (kind : ImportOrExport)
  | target (t : Target)
  | importCall (phase : Phase) (count : Nat)
  | available (ctx : Context) (form : Form)
  | defaultForm (f : DefaultForm)
  | endModuleItem (explicitOrAsi : Bool)
  | exportStar (punctuator : Bool)
  | loopBinding (bound declared : String)
  | classCondition (fact : Classes.Observation)
  | scope (claim : Scopes.Claim)
  deriving Repr

inductive Allowed : Observation → Prop where
  | names : Index.Valid i → Allowed (.names i)
  | attributeKeys : List.Nodup xs → Allowed (.attributeKeys xs)
  | exportName : WellFormed s → Allowed (.exportName s)
  | localExport : Allowed (.localExport true)
  | identifier : Names.Permitted true req → req.word.text ≠ "await" → Allowed (.identifier req)
  | keyword {name : Names.Spelled} : name.escaped = false → name.text = k → Allowed (.keyword name k)
  | placement : Positioned p k → Allowed (.placement p k)
  | target : Writable t → Allowed (.target t)
  | importCall : 0 < n → Allowed (.importCall p n)
  | available : Available c x → Allowed (.available c x)
  | defaultForm : DefaultProduction f → Allowed (.defaultForm f)
  | endModuleItem : Allowed (.endModuleItem true)
  | exportStar : Allowed (.exportStar true)
  | loopBinding : x ≠ y → Allowed (.loopBinding x y)
  | classCondition : Classes.Allowed fact → Allowed (.classCondition fact)
  | scope : Scopes.Permitted true claim → Allowed (.scope claim)

def allowed : Observation → Bool
  | .names i => i.valid
  | .attributeKeys ks => distinct ks
  | .exportName s => wellFormed s
  | .localExport ok | .endModuleItem ok | .exportStar ok => ok
  | .identifier req => (Names.violation true req).isNone && !(req.word.text == "await")
  | .keyword name k => name.raw k
  | .placement p k => positioned p k
  | .target t => writable t
  | .importCall _ n => decide (0 < n)
  | .available c x => available c x
  | .defaultForm f => defaultOk f
  | .loopBinding x y => !(x == y)
  | .classCondition fact => Classes.allowed fact
  | .scope claim => Scopes.permitted true claim

theorem Allowed.checked {q} (h : Allowed q) : allowed q = true := by
  cases h with
  | names ok => exact index_iff.mpr ok
  | attributeKeys ok => exact distinct_iff.mpr ok
  | exportName ok => exact ok.checked
  | @identifier req ok ne =>
    have diff : (req.word.text == "await") = false := decide_eq_false ne
    dsimp only [allowed]
    rw [ok.accepted, diff]; rfl
  | @keyword k name plain eq =>
    have same : (name.text == k) = true := decide_eq_true eq
    dsimp only [allowed, Names.Spelled.raw]
    rw [plain, same]; rfl
  | placement ok => exact positioned_iff.mpr ok
  | target ok => exact writable_iff.mpr ok
  | importCall positive => exact decide_eq_true positive
  | available ok => cases ok <;> rfl
  | defaultForm ok => cases ok <;> rfl
  | @loopBinding x y ne =>
    have diff : (x == y) = false := decide_eq_false ne
    dsimp only [allowed]; rw [diff]; rfl
  | classCondition ok => exact ok.checked
  | scope ok => exact ok.checked
  | _ => rfl

end JsProof.Test262.Negative.ModuleErrors
