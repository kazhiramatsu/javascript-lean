import ObjectRegExpLegacyAccessGet
import ObjectRegExpLegacyAccessCompile
import Test262Reflexivity

set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpLegacyAccess.Tests

def h : World Nat := ⟨[constructor none,{prototype := some 0}],initial 0⟩
def advanced (u : World Nat) := {u with extra := {u.extra with external := u.extra.external+1}}
def alarm : Convert Nat := fun u x => (.throwValue x,advanced u)
def stored : Convert Nat := fun u _ => (.normal [65],advanced u)
def input := Name.field .input false

theorem aliases : (Name.field .left true).units = [36,96] ∧
    (Name.field .right true).units = [36,39] ∧
    (Name.capture .nine).units = [36,57] := ⟨rfl,rfl,rfl⟩

theorem getter_empty : call 0 alarm input.getter (.object 0) [] h =
    (.normal (.primitive (.text [])),h) := by kernel_rfl

theorem invalid_sentinel :
    call 0 alarm input.getter (.object 0) [] {h with extra := invalid h.extra} =
      (.typeError,{h with extra := invalid h.extra}) := by kernel_rfl

theorem direct_wrong : call 0 alarm (setterId true) .undef [] h = (.typeError,h) := by
  kernel_rfl

theorem writes : call 0 stored (setterId false) (.object 0) [.undef] h =
    (.normal .undef,assign (advanced h) [65]) := by kernel_rfl

theorem side_effect : call 0 alarm (setterId true) (.object 0) [.symbol 1] h =
    (.throwValue (.symbol 1),advanced h) := by kernel_rfl

theorem getter_wrong : get (call 0 alarm) h 1 input.key (.object 1) 2 =
    some (.typeError,h) := by kernel_rfl

theorem cross_wrong : set (call 0 alarm) h 0 input.key .undef (.object 1) 1 =
    some (.typeError,h) := by kernel_rfl

theorem no_setter : set (call 0 alarm) h 1 (Name.capture .one).key .undef (.object 1) 2 =
    some (.normal false,h) := by kernel_rfl

def runtime : RegExpRecompile.Runtime Nat Unit :=
  ⟨fun _ _ => none,fun _ _ => none,fun _ _ _ u => (.typeError,u)⟩

def memory : RegExpRecompile.Memory Nat Unit :=
  ⟨⟨[{}],()⟩,fun i => if i = 0 then some ⟨[],[],3⟩ else none⟩

def test (b : Option Brand) := compile runtime 0 (fun _ => b) memory (.object 0) .undef .undef

theorem cross_realm : test (some (allocate 1 7 7)) = some (.typeError,memory) := by
  kernel_rfl

theorem disabled : test (some (allocate 0 7 9)) = some (.typeError,memory) := by
  kernel_rfl

theorem unavailable : test none = none := by kernel_rfl

theorem enabled : test (some (allocate 0 7 7)) = none := by kernel_rfl

#print axioms JsProof.Objects.RegExpLegacyAccess.Tests.aliases
#print axioms JsProof.Objects.RegExpLegacyAccess.Tests.getter_empty
#print axioms JsProof.Objects.RegExpLegacyAccess.Tests.invalid_sentinel
#print axioms JsProof.Objects.RegExpLegacyAccess.Tests.direct_wrong
#print axioms JsProof.Objects.RegExpLegacyAccess.Tests.writes
#print axioms JsProof.Objects.RegExpLegacyAccess.Tests.side_effect
#print axioms JsProof.Objects.RegExpLegacyAccess.Tests.getter_wrong
#print axioms JsProof.Objects.RegExpLegacyAccess.Tests.cross_wrong
#print axioms JsProof.Objects.RegExpLegacyAccess.Tests.no_setter
#print axioms JsProof.Objects.RegExpLegacyAccess.Tests.cross_realm
#print axioms JsProof.Objects.RegExpLegacyAccess.Tests.disabled
#print axioms JsProof.Objects.RegExpLegacyAccess.Tests.unavailable
#print axioms JsProof.Objects.RegExpLegacyAccess.Tests.enabled

end JsProof.Objects.RegExpLegacyAccess.Tests
