import ObjectLiteralProtocolGates

/-! A plain replace call has no global preflight. The receiver and
template are passed unchanged to @@replace. A custom arrow has priority
over every literal fallback and returns the declared string directly. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralProtocol
open Values (Text Number)
open Strings
open Occurrence (At)
open Replacement (Matches expand)
open LiteralCursor (heap)
open LiteralMatrix (Source)
open Strings.Protocol (Input Edition)
open LiteralCursor (api route performed)
open RegExpReplace (render unboxed)

def plain (s t : Text) : Input := ⟨.replace,text s,.object 0,text t⟩

variable {S : Type}

def applyReplace (q : Text) (h : Heap S) :
    Value → Value → List Value → Option (Outcome S Value)
  | .object 13,.object 0,[subject,replacement] =>
    RegExpReplace.run (api q) (render (route q) unboxed 0) h (.object 0) subject replacement
  | _,_,_ => none

def direct (q : Text) : Protocol.Ops S :=
  let exec := route (S := S) q
  { strings := {exec.strings with
      conversion := {exec.strings.conversion with
        get := query exec.getter,call := applyReplace q}}
    symbol := symbols
    primitiveGet := fun _ _ _ => none }

theorem forwarded {q s t : Text} {tail : List Object} {extra : S} {n : Nat}
    {out : Outcome S Value}
    (done : performed q (heap n tail extra) s t out) :
    Protocol.Executed .es2025 (direct q) (plain s t) (heap n tail extra) (out.map some) := by
  have get : Protocol.getV (direct q) (heap n tail extra) (plain s t) =
      some (.normal (.object 13),heap n tail extra) := rfl
  exact Protocol.Then.normal get (Protocol.Invoked.called rfl rfl (RegExpReplace.run_iff.mpr done))

def overrideTable (flag : Text) : Heap Unit :=
  ⟨[{prototype := some 1,properties :=
      [(matching,.fresh (.primitive (.flag true))),
       (replacing,.fresh (.object 2)),(Protocol.flags,.fresh (text flag))]},
    {},{prototype := some 3},{}],()⟩

def overrideMethod (value : Text) (h : Heap Unit) :
    Value → Value → List Value → Option (Outcome Unit Value)
  | .object 2,.object 0,[_,_] => some (.normal (text value),h)
  | _,_,_ => none

def custom (value : Text) : Protocol.Ops Unit :=
  {guardFake with strings := {guardFake.strings with
    conversion := {guardFake.strings.conversion with
      callable := fun _ f => decide (f = .object 2),call := overrideMethod value}}}

theorem custom_return (flag value s t : Text) :
    Protocol.Executed .es2025 (custom value) (plain s t) (overrideTable flag)
      (.normal (some (text value)),overrideTable flag) := Protocol.run_iff.mp rfl

theorem replacement {s q t : Text} (src : Text.Representable s)
    (room : s.length < ArraySearch.limit) (pat : Text.Representable q)
    (template : Text.Representable t) (origin : Home) :
    ∃ tail, Protocol.Executed .es2025 (direct q) (plain s t) (heap 0 [] origin)
      (.normal (some (text (Replacement.applyText .all s q t))),heap 0 tail origin) := by
  obtain ⟨tail,_,_,done⟩ := LiteralCursor.replace src.1 room pat template 0 [] origin
  exact ⟨tail,forwarded done⟩

end JsProof.Objects.LiteralProtocol
