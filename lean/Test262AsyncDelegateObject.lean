import Test262AsyncDelegateSyntax
import ObjectAccess

/-!
The ordinary object graph has disjoint logical identities. The source
object, iterator, next result, saved rejection reason, sentinel, TypeError
and Number prototype occupy 0 through 6. Identities 7 and 8 are reserved
for the resolving functions. The generator publishes fresh result objects
9 and 17. Functions start at 10 and fresh empty records at 20.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncDelegate
open Objects (ObjectId Descriptor Object Key)

inductive Site where
  | asynchronous
  | synchronous
  | next
  | thenKey
  | done
  | value
  | poison
  deriving DecidableEq

def Site.fn : Site → ObjectId
  | .asynchronous => 10
  | .synchronous => 11
  | .next => 12
  | .thenKey => 13
  | .done => 14
  | .value => 15
  | .poison => 16

def siteAt : ObjectId → Option Site
  | 10 => some .asynchronous
  | 11 => some .synchronous
  | 12 => some .next
  | 13 => some .thenKey
  | 14 => some .done
  | 15 => some .value
  | 16 => some .poison
  | _ => none

theorem site_roundtrip (s : Site) : siteAt s.fn = some s := by cases s <;> rfl

def Site.owner : Site → ObjectId
  | .asynchronous | .synchronous => 0
  | .next => 1
  | .thenKey | .done | .value => 2
  | .poison => 6

def Site.key : Site → Key
  | .asynchronous => .symbol 0
  | .synchronous => .symbol 1
  | .next => .string [110,101,120,116]
  | .thenKey | .poison => .string [116,104,101,110]
  | .done => .string [100,111,110,101]
  | .value => .string [118,97,108,117,101]

def Setup.member (q : Setup) : Site → Member
  | .asynchronous => q.fields.asynchronous
  | .synchronous => q.fields.sync
  | .next => q.fields.next
  | .thenKey => q.fields.thenKey
  | .done => q.fields.done
  | .value => q.fields.value
  | .poison => if q.poisoned then .method .trap else .absent

def Atom.literal (site : Site) : Atom → Objects.Value
  | .undef => .undef
  | .null => .primitive .null
  | .flag b => .primitive (.flag b)
  | .num n => .primitive (.number (Values.Number.ofNat n))
  | .text s => .primitive (.text s)
  | .symbol id => .symbol (if id < 2 then id else site.fn)
  | .empty => .object (site.fn + 10)

def Member.field (site : Site) : Member → Option Descriptor
  | .absent => none
  | .data x => some (.fresh (x.literal site))
  | .getter _ => some (.accessor (some site.fn) none true true)
  | .method _ => some (.fresh (.object site.fn))

def record (q : Setup) (sites : List Site) : Object :=
  {properties := sites.filterMap (fun s => ((q.member s).field s).map (fun d => (s.key,d)))}

inductive Effect where
  | read (site : Site) (receiver : ObjectId)
  | call (site : Site) (receiver : Objects.Value) (arguments : List Objects.Value)
  deriving DecidableEq

structure Journal where
  effects : List Effect := []
  calls : Nat := 0
  deriving DecidableEq

abbrev Store := Objects.Heap Journal
abbrev Reply := Objects.Completion Objects.Value

def resultOrder (q : Setup) : List Site :=
  match q.fields.thenKey with
  | .data _ => [.thenKey,.value,.done]
  | _ => [.thenKey,.done,.value]

def initial (q : Setup) (j : Journal := {}) : Store :=
  {extra := j, nodes :=
    [record q [.synchronous,.asynchronous],record q [.next],
      record q (resultOrder q),{},{},{},record q [.poison]] ++ List.replicate 20 {}}

def note (h : Store) (e : Effect) : Store :=
  {h with extra := {h.extra with effects := h.extra.effects ++ [e]}}

def counted (h : Store) : Store :=
  {h with extra := {h.extra with calls := h.extra.calls + 1}}

def invoke (site : Site) (h : Store) : Body → Reply × Store
  | .raises => (.throwValue (.object 3),h)
  | .trap => (.throwValue (.object 4),h)
  | .count undef => (.normal (if undef then .undef else .primitive .null),counted h)
  | .literal a => (.normal (a.literal site),h)
  | .iterator => (.normal (.object 1),h)
  | .result => (.normal (.object 2),h)

def call (q : Setup) : Objects.Calls Journal := fun fn receiver args h =>
  match siteAt fn with
  | none => (.typeError,h)
  | some site =>
    match q.member site with
    | .method b | .getter b => invoke site (note h (.call site receiver args)) b
    | _ => (.typeError,h)

def read (q : Setup) (h : Store) (site : Site) : Option (Reply × Store) :=
  Objects.get (call q) (note h (.read site site.owner)) site.owner site.key (.object site.owner) 1

def applyValue (q : Setup) (h : Store) (receiver : ObjectId) (args : List Objects.Value) :
    Objects.Value → Reply × Store
  | .object fn => call q fn (.object receiver) args h
  | _ => (.typeError,h)

theorem method_body {q : Setup} {s : Site} {b : Body} (isMethod : q.member s = .method b)
    (h : Store) (id : ObjectId) (args : List Objects.Value) :
    applyValue q h id args (.object s.fn) =
      invoke s (note h (.call s (.object id) args)) b := by
  simp only [applyValue,call,site_roundtrip,isMethod]

theorem getter_body {q : Setup} {s : Site} {b : Body} (isGetter : q.member s = .getter b)
    (h : Store) (id : ObjectId) :
    call q s.fn (.object id) [] h = invoke s (note h (.call s (.object id) [])) b := by
  simp only [call,site_roundtrip,isGetter]

theorem non_callable (q : Setup) (h : Store) (s : Site) (a : Atom)
    (receiver : ObjectId) (args : List Objects.Value) :
    applyValue q h receiver args (a.literal s) = (.typeError,h) := by
  cases a <;> cases s <;> rfl

end JsProof.Test262.AsyncDelegate
