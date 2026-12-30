import ObjectIntlEmptyOptionsSpread
import ObjectIntlEmptyOptionsWrites
import Test262IntlEmptyOptionsLex

/-!
Spreading the three dense lists preserves argument order. Carry the
post-state from each construction into the next one. Locale-data
selection remains abstract, with the year-presence hypothesis explicit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlEmptyOptions
open Values Objects


open Intl.EmptyOptions
open Intl.Snapshot (Payload Family afterwards)
open Intl (register initialized initialized_here)
open Intl.Options (ascii)

def carry (f : Family) (d : Payload) (h : Store) : Store :=
  match f with
  | .list | .segmenter => fresh h
  | .relative => (fresh (numeric (fresh h) d.numbers)).allocate {} |>.2

def after (f : Family) (d : Payload) (h : Store) := afterwards f false d (carry f d (fresh h))

structure Created (f : Family) (d : Payload) (h : Store) : Prop where
  allocated : (fresh h).node h.nodes.length = some {}
  ready : Prepared f (fresh h) d
  brand : ∀ old, initialized (register old h.nodes.length f.service)
    f.service.name (.object h.nodes.length) = true

theorem created (f : Family) (d : Payload) (h : Store) : Created f d h :=
  ⟨h.node_allocate _,prepared _ _ _,fun old => initialized_here old _ _⟩

inductive Loop (f : Family) (d : Payload) (array : ObjectId) :
    List Arguments → Store → Store → Prop where
  | done : Loop f d array [] h h
  | next : ArgumentList h array a → stage h array a = t →
      Created f d t → (∀ old, Resolved f (carry f d (fresh t)) d old t.nodes.length) →
      Loop f d array rest (after f d t) out → Loop f d array (a::rest) h out

theorem loop (f : Family) (d : Payload) (array : ObjectId) (xs : List Arguments) (h : Store) :
    ∃ out, Loop f d array xs h out := by
  induction xs generalizing h with
  | nil => exact ⟨h,.done⟩
  | cons a xs ih =>
    obtain ⟨out,more⟩ := ih (after f d (stage h array a))
    exact ⟨out,.next (arguments h array a) rfl (created _ _ _) (fun _ => resolve _ _ _ _ _) more⟩

def Complete : Program → Prop
  | .poison .nested => Installs .nested ∧
      ∀ d, Created .relative d (installed Poison.nested.names)
  | .poison (.fields f) => Installs (.fields f) ∧
      ∀ d array, ∃ out, Loop f d array [.none,.empty,.explicit] (installed (Poison.fields f).names) out
  | .compare o => ∀ year, Assumption o year → Compared o year
  | .plural => Plural

theorem complete (p : Program) : Complete p := by
  cases p with
  | compare => exact fun year _ => compared _ year
  | plural => exact plural
  | poison kind =>
    cases kind with
    | nested => exact ⟨nested,fun d => created _ d _⟩
    | fields f => exact ⟨fields f,fun d array => loop f d array _ _⟩

def verify (profile : Profile) (p : Program) := decide (p.profile = profile)
def Passed (profile : Profile) (p : Program) := p.profile = profile ∧ Complete p

theorem verified {profile : Profile} {p : Program} (ok : verify profile p = true) :
    Passed profile p := ⟨of_decide_eq_true ok,complete p⟩

end JsProof.Test262.IntlEmptyOptions
