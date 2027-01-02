import JSourceCallPositionLex

/-!
The nth projected token comes from the nth original Flow token on
every accepted input. When byte validation succeeds, every such
occurrence also has its checked physical spelling. Later tokens are
strictly farther to the right, even for the same spelling.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallPosition
open Typed CallTree CallReader
open Pipe (Package)

variable {source : String} {q child other : Code} {p : Package} {args : List Code}
  {i j a b : Nat} {k l : Token} {path alt : List Nat}

variable {doc : Document} {line : Bool} {ts : Raw} {t u : RawToken} {ks : Tokens}

theorem projected_get (seen : project line ts = some ks) (hit : ks[i]? = some k) :
    ∃ t, ts[i]? = some t ∧ classify t.kind = some k := by
  induction ts generalizing ks line i with
  | nil =>
    rw [project] at seen
    cases seen
    cases hit
  | cons t ts ih =>
    rw [project] at seen
    split at seen
    · cases seen
    obtain ⟨first,classification,rest⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨tail,proj,res⟩ := Option.bind_eq_some_iff.mp rest
    cases res
    cases i with
    | zero =>
      cases hit
      exact ⟨t,rfl,classification⟩
    | succ i => exact ih proj hit

theorem raw_anchor (accepted : CallReader.read source = some q)
    (hit : (written q)[i]? = some k) :
    ∃ ts t, Flow.Reader.lex source = .ok ts ∧ ts[i]? = some t ∧ classify t.kind = some k := by
  obtain ⟨ts,lexed,aligned⟩ := Parsed.stream (read_iff.mp accepted)
  obtain ⟨t,found,kind⟩ := projected_get aligned hit
  exact ⟨ts,t,lexed,found,kind⟩

theorem check_hit (checked : checkBytes source a ts ks = true)
    (raw : ts[i]? = some t) (hit : ks[i]? = some k) :
    a ≤ t.pos ∧ t.pos + width k ≤ source.utf8ByteSize ∧ Spells source t.pos k := by
  induction ts generalizing ks a i with
  | nil => cases raw
  | cons u us ih =>
    cases ks with
    | nil => cases hit
    | cons z zs =>
      rw [checkBytes,Bool.and_eq_true,decide_eq_true_eq] at checked
      cases i with
      | zero =>
        cases raw
        cases hit
        exact ⟨checked.1.1,checked.1.2.1,checked.1.2.2.2⟩
      | succ i =>
        obtain ⟨bound,rest⟩ := ih checked.2 raw hit
        exact ⟨Nat.le_trans checked.1.1 (Nat.le_trans (Nat.le_add_right _ _) bound),rest⟩

theorem check_lt (checked : checkBytes source a ts ks = true)
    (lt : i < j) (first : ts[i]? = some t) (last : ts[j]? = some u)
    (kind : ks[j]? = some l) : t.pos < u.pos := by
  induction ts generalizing ks i j a with
  | nil => cases first
  | cons v vs ih =>
    cases ks with
    | nil => cases kind
    | cons z zs =>
      rw [checkBytes,Bool.and_eq_true] at checked
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | zero =>
          cases first
          have bound := (check_hit (i := j) checked.2 last kind).1
          exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (width_pos z)) bound
        | succ i => exact ih checked.2 (Nat.lt_of_succ_lt_succ lt) first last kind

def byte (doc : Document) (i : Nat) := doc.stream[i]?.map Flow.Reader.Token.pos

structure Anchor (source : String) (doc : Document) (i : Nat) (k : Token) (pos : Nat) : Prop where
  token : (written doc.tree)[i]? = some k
  occurrence : ∃ t, doc.stream[i]? = some t ∧ classify t.kind = some k ∧ t.pos = pos
  bound : pos + width k ≤ source.utf8ByteSize
  spells : Spells source pos k

theorem Anchor.position (h : Anchor source doc i k a) : byte doc i = some a := by
  obtain ⟨_,found,_,rfl⟩ := h.occurrence
  rw [byte,found]; rfl

theorem Indexed.anchor (h : Indexed source doc) (hit : (written doc.tree)[i]? = some k) :
    ∃ pos, Anchor source doc i k pos := by
  obtain ⟨t,raw,kind⟩ := projected_get h.projected hit
  obtain ⟨_,bound,spells⟩ := check_hit h.checked raw hit
  exact ⟨t.pos,hit,⟨_,raw,kind,rfl⟩,bound,spells⟩

theorem Indexed.ordered (h : Indexed source doc) (lt : i < j)
    (first : Anchor source doc i k a) (last : Anchor source doc j l b) : a < b := by
  obtain ⟨t,raw,_,rfl⟩ := first.occurrence
  obtain ⟨u,endAt,_,rfl⟩ := last.occurrence
  exact check_lt h.checked lt raw endAt last.token

end JsProof.JSCert.Source.CallPosition

#print axioms JsProof.JSCert.Source.CallPosition.projected_get
#print axioms JsProof.JSCert.Source.CallPosition.raw_anchor
#print axioms JsProof.JSCert.Source.CallPosition.check_hit
#print axioms JsProof.JSCert.Source.CallPosition.check_lt
#print axioms JsProof.JSCert.Source.CallPosition.Anchor.position
#print axioms JsProof.JSCert.Source.CallPosition.Indexed.anchor
#print axioms JsProof.JSCert.Source.CallPosition.Indexed.ordered
