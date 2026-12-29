import Test262JSONInterceptor
import Test262JSONForwardLex

/-! Each non-empty key captures a fresh three-element array. The
replacer returns its exact second argument, preserving object identity.
The empty-key test applies to every occurrence, including nested ones. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONReplacerArguments
open Objects
open Values (Text)
open GeneratorMeta (V)
open JSONMethodState (State Info)
open JSONForwardWrite (push Pushed pushed)
open Objects.Assign (bind_some_iff)

def record (recv : V) (key : Text) (v : V) :=
  Arrays.build (some 1) 3 [some recv,some (.primitive (.text key)),some v]

def body (log : ObjectId) : JSONInterceptor.Body :=
  fun s recv key v => do
    if key.isEmpty then return (.normal v,s)
    let (i,t) := s.allocate (record recv key v)
    let u ← push t log (.object i)
    return (.normal v,u)

theorem empty (log s recv v) :
    body log s recv [] v = some (.normal v,s) := rfl

theorem appended {log s recv key v reply} (nonempty : key.isEmpty = false)
    (ok : body log s recv key v = some reply) :
    ∃ i t u, s.allocate (record recv key v) = (i,t) ∧
      Pushed t log (.object i) u ∧ reply = (.normal v,u) := by
  unfold body at ok
  rw [nonempty] at ok
  obtain ⟨u,grew,last⟩ := bind_some_iff.mp ok
  exact ⟨_,_,u,rfl,pushed grew,(Option.some.inj last).symm⟩

abbrev Bindings := List (String × JSONCallback.Expr)
open JSONCallback (World evaluate bindName)

def declarations : World → Bindings → Option World
  | w,[] => some w
  | w,(name,expr)::rest => do
    let (v,t) ← evaluate w expr
    declarations (bindName t name v) rest

inductive Declared : World → Bindings → World → Prop where
  | nil : Declared w [] w
  | cons : evaluate w expr = some (v,t) → Declared (bindName t name v) rest u →
      Declared w ((name,expr)::rest) u

theorem declared {w bs t} (ok : declarations w bs = some t) : Declared w bs t := by
  induction bs generalizing w with
  | nil => cases ok;exact .nil
  | cons pair rest ih =>
    obtain ⟨name,expr⟩ := pair
    rw [declarations] at ok
    obtain ⟨⟨v,u⟩,got,next⟩ := bind_some_iff.mp ok
    exact .cons got (ih next)

end JsProof.Test262.JSONReplacerArguments
