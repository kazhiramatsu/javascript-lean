import Frontend
import SourceFacts
import ValueContract

/- Link in declaration order. Duplicate contracts, surplus contracts, a
   missing private helper or a renamed parameter all prevent certification. -/
set_option backward.match.sparseCases false

namespace JsProof.Values

private def distinct : List String → Bool
  | [] => true
  | x :: xs => !(xs.any (fun y => decide (x = y))) && distinct xs

private theorem absent_name {x : String} {xs : List String}
    (no : xs.any (fun y => decide (x = y)) = false) : x ∉ xs := by
  intro mem
  induction xs with
  | nil => cases mem
  | cons a tail ih =>
    rw [List.any_cons] at no
    rcases List.mem_cons.mp mem with rfl|h
    · simp only [decide_true, Bool.true_or] at no
      cases no
    · apply ih _ h
      cases eq : decide (x = a) with
      | true => rw [eq] at no; cases no
      | false => rw [eq] at no; exact no

private theorem distinct_names {xs} (h : distinct xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons a tail ih =>
    rw [distinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.mpr ⟨absent_name h.1, ih h.2⟩

private def seek (name : String) : List Spec.Entry → Option Spec.Entry
  | [] => none
  | c :: cs => if name = c.name then some c else seek name cs

private def attach (cs : List Spec.Entry) : List Decl → Result Program
  | [] => .ok []
  | d :: ds =>
    match seek d.name cs with
    | none => reject "missing-contract" d.name d.offset
    | some c =>
      if d.param = c.param then
        match attach cs ds with
        | .error e => .error e
        | .ok fs => .ok (⟨d, c.domain, c.pre, c.post⟩ :: fs)
      else reject "argument-mismatch" d.name d.offset

def link (ds : List Decl) (cs : List Spec.Entry) : Result Program :=
  let names := ds.map Decl.name
  let contracts := cs.map Spec.Entry.name
  if distinct contracts then
    if included contracts names then
      if included names contracts then attach cs ds
      else reject "missing-contract" "every function needs a specification"
    else reject "unexpected-contract" "no such function in the module"
  else reject "duplicate-contract" "expected unique specification names"

def frontend (file source spec : String) : Result Program := do
  let ds ← Source.parseAll source
  let cs ← Spec.parseAll file spec
  link ds cs

theorem frontend_of_stages {file source spec ds cs p}
    (a : Source.parseAll source = .ok ds) (b : Spec.parseAll file spec = .ok cs)
    (c : link ds cs = .ok p) : frontend file source spec = .ok p := by
  unfold frontend
  rw [a,b]
  exact c

def Matched (f : Function) (c : Spec.Entry) : Prop :=
  f.name = c.name ∧ f.param = c.param ∧ f.domain = c.domain ∧ f.pre = c.pre ∧ f.post = c.post

private theorem seek_match {name cs c} (h : seek name cs = some c) : c ∈ cs ∧ name = c.name := by
  induction cs with
  | nil => cases h
  | cons a cs ih =>
    rw [seek] at h
    split at h
    next yes => cases h; exact ⟨.head _, yes⟩
    next =>
      obtain ⟨m, same⟩ := ih h
      exact ⟨.tail _ m, same⟩

private theorem attached {ds cs p} (h : attach cs ds = .ok p) :
    p.map Function.toDecl = ds ∧ ∀ f ∈ p, ∃ c ∈ cs, Matched f c := by
  induction ds generalizing p with
  | nil => cases h; exact ⟨rfl, fun _ mem => by cases mem⟩
  | cons d ds ih =>
    rw [attach] at h
    cases key : seek d.name cs with
    | none => rw [key] at h; cases h
    | some c =>
      obtain ⟨mem,same⟩ := seek_match key
      rw [key] at h
      dsimp only at h
      by_cases arg : d.param = c.param
      · rw [ite_eq_left arg] at h
        cases rest : attach cs ds with
        | error => rw [rest] at h; cases h
        | ok tail =>
          rw [rest] at h
          cases h
          obtain ⟨order, all⟩ := ih rest
          constructor
          · rw [List.map_cons, order]
          · intro f hf
            rcases List.mem_cons.mp hf with rfl|other
            · exact ⟨c, mem, same, arg, rfl, rfl, rfl⟩
            · exact all f other
      · rw [ite_eq_right arg] at h
        cases h

structure Bound (file source spec : String) (p : Program) : Prop where
  checked : frontend file source spec = .ok p
  parsed : Source.parseAll source = .ok (p.map Function.toDecl)
  facts : Source.FileFacts source (p.map Function.toDecl)
  contracts : ∃ cs, Spec.parseAll file spec = .ok cs ∧
    SameNames ((p.map Function.toDecl).map Decl.name) (cs.map Spec.Entry.name) ∧
    ∀ f ∈ p, ∃ c ∈ cs, Matched f c

theorem binding {file source spec p} (h : frontend file source spec = .ok p) :
    Bound file source spec p := by
  have parsed := h
  unfold frontend at parsed
  cases raw : Source.parseAll source with
  | error => rw [raw] at parsed; cases parsed
  | ok ds =>
    rw [raw] at parsed
    cases specRead : Spec.parseAll file spec with
    | error => rw [specRead] at parsed; cases parsed
    | ok cs =>
      rw [specRead] at parsed
      change link ds cs = .ok p at parsed
      simp only [link] at parsed
      split at parsed <;> try contradiction
      rename_i unique
      split at parsed <;> try contradiction
      rename_i right
      split at parsed <;> try contradiction
      rename_i left
      obtain ⟨order,matchesAll⟩ := attached parsed
      subst ds
      have facts := Source.parseAll_sound raw
      exact ⟨h, raw, facts, cs, specRead,
        checkNames facts.unique (distinct_names unique) left right, matchesAll⟩

theorem Bound.unique {file source spec p q}
    (a : Bound file source spec p) (b : Bound file source spec q) : p = q :=
  Except.ok.inj (a.checked.symm.trans b.checked)

theorem Bound.supported {file source spec p} (h : Bound file source spec p)
    (small : source.utf8ByteSize ≤ 9007199254740991) {f} (mem : f ∈ p) :
    f.body.all Atom.supported = true := by
  have sub : f.toDecl ∈ p.map Function.toDecl := by
    clear h
    induction p with
    | nil => cases mem
    | cons g gs ih =>
      rw [List.map_cons]
      rcases List.mem_cons.mp mem with rfl|m
      · exact .head _
      · exact .tail _ (ih m)
  exact Source.parseAll_supported h.parsed small sub

end JsProof.Values
