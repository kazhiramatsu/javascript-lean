import Test262ArrayLocaleElementsArgsRead
import ObjectArrayLocale
import ObjectArrayJoinDense
import ObjectIteratorIndexedDrain
import ObjectInvoke

/-!
One-element receivers never need a list separator. A spy object has
a real callable method. Its rest parameter must be a fresh empty array.
A nullish receiver element bypasses all property method lookup. The
unobserved sentinel has a distinct identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLocaleElements
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Args
open ProtoRealm.Read (take Reader)
open JsProof.Test262.Runtime (Lexeme)
open GeneratorMeta (ascii)


def Arg.value : Arg → V
  | .missing => .undef
  | .unique => .object 2
  | .label t => .primitive (.text t)

def Row.actual (r : Row) := r.args.map Arg.value

def parameters (intl : Bool) (xs : List V) :=
  if intl then [xs.headD .undef,xs.tail.headD .undef] else []

def labelKey := key "toLocaleString"
def sentinelKey := key "toString"

abbrev Memory := Heap (Option (List V))

def spy := ({} : Object).put labelKey (.fresh (.object 1))
def sentinel := ({} : Object).put sentinelKey (.fresh (.object 3))

def initial : Memory := ⟨[spy,{},sentinel,{}],none⟩
def final : Memory := {initial with extra:=some []}

def observer : Invocation.Operations (Option (List V)) where
  realm := ⟨0,fun _ => none,fun s _ _ => s⟩
  get h i k v := Objects.get (fun _ _ _ u => (.typeError,u)) h i k v 4
  callable _ i := i == 1 || i == 3
  call h i self args := do
    guard (i = 1 ∧ self = .object 0)
    guard (h.extra.isNone && args.isEmpty)
    return (.normal (str "ok"),{h with extra:=some args})

def ops (v : V) : TypedArrays.Locale.Ops (Option (List V)) where
  base := ArrayJoin.Dense.base (ArrayJoin.Dense.array id [v]) 4
  invoke h x args := Invocation.invoke observer h x labelKey args
  text h v := do
    let .primitive (.text s) := v | none
    return (.normal s,h)

def Seen (v : V) (args : List V) (u : Memory) (reply : Text) :=
  ∀ sep, ArrayLocale.Ran (ops v) initial (.object 4) sep args (.normal reply,u) 1

theorem measured (v : V) (args : List V) :
    ArrayJoin.measure ((ops v).adapt args) initial 4 = some (.normal 1,initial) := by
  have got : (ops v).base.get initial 4 Assign.lengthKey =
      some (.normal (.primitive (.number (.ofNat 1))),initial) := rfl
  rw [ArrayJoin.length_read (ops:=(ops v).adapt args) got]
  change some (Objects.Completion.normal (ArraySearch.toLength
    (ArraySearch.truncate (.ofNat 1))),initial) = _
  rw [ArraySearch.length_nat (by decide)]

theorem observed {v : V} {args : List V} {u : Memory} {reply : Text}
    (hit : ArrayJoin.element ((ops v).adapt args) initial v = some (.normal reply,u))
    (fits : reply.length ≤ 9007199254740991) : Seen v args u reply := by
  intro sep
  have picks : ArrayJoin.Picks ((ops v).adapt args) 4 initial 0 [reply] u :=
    .more (t:=initial) (u:=u)
      (ArrayJoin.Dense.indexed id (xs:=[v]) (i:=0) (x:=v) (show 1 ≤ Arrays.maxLength by decide) rfl 4 initial)
      hit .done
  exact ArrayLocale.from_pieces (sep:=sep) (measured v args) picks fits

theorem undefined (args : List V) : Seen .undef args initial [] :=
  observed rfl (Nat.zero_le _)

theorem null (args : List V) : Seen (.primitive .null) args initial [] :=
  observed rfl (Nat.zero_le _)

theorem calls (args : List V) :
    Seen (.object 0) (parameters false args) final (ascii "ok") :=
  observed rfl (by decide)

theorem checks (args : List V) :
    Invocation.Invoked observer initial (.object 0) labelKey (parameters false args)
      (.normal (str "ok"),final) :=
  Invocation.invoke_iff.mp rfl

theorem onlyEmpty (args : List V) (r : Outcome (Option (List V)) V)
    (called : Invocation.Invoked observer initial (.object 0) labelKey args r) :
    args = [] := by
  cases args with
  | nil => rfl
  | cons x xs =>
    have bad : Invocation.invoke observer initial (.object 0) labelKey (x::xs) = none := rfl
    rw [Invocation.invoke_iff.mpr called] at bad
    cases bad

end Args
end JsProof.Test262.ArrayLocaleElements
