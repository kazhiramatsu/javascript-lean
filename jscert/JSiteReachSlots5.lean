import JSiteReachControl

namespace JsProof.JSCert.Typed.Reach
open Concrete Total
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem marker922 : Index "stat_for_2" none [] := by decide +kernel
theorem marker923 : Index "stat_for_3" (some ("stat_for_3",3,true)) [] := by decide +kernel
theorem marker924 : Index "stat_for_4" none [] := by decide +kernel
theorem marker925 : Index "stat_for_5" (some ("stat_for_5",3,false)) [] := by decide +kernel
theorem marker926 : Index "stat_for_6" none [] := by decide +kernel
theorem marker927 : Index "stat_for_7" none [] := by decide +kernel
theorem marker928 : Index "stat_for_8" none [] := by decide +kernel
theorem marker929 : Index "stat_for_9" (some ("stat_for_9",4,true)) [] := by decide +kernel
theorem marker931 : Index "stat_for_var_1" (some ("stat_for_var_1",0,false)) [] := by decide +kernel
theorem marker933 : Index "stat_if_1" (some ("stat_if_1",0,true)) [] := by decide +kernel
theorem marker935 : Index "stat_label_1" (some ("stat_label_1",1,false)) [] := by decide +kernel
theorem marker937 : Index "stat_return_1" (some ("stat_return_1",0,true)) [] := by decide +kernel
theorem marker939 : Index "stat_switch_1" (some ("stat_switch_1",0,true)) [] := by decide +kernel
theorem marker940 : Index "stat_switch_2" (some ("stat_switch_2",0,false)) [] := by decide +kernel
theorem marker941 : Index "stat_switch_default_5" none [] := by decide +kernel
theorem marker942 : Index "stat_switch_default_6" (some ("stat_switch_default_6",0,false)) [] := by decide +kernel
theorem marker943 : Index "stat_switch_default_7" none [] := by decide +kernel
theorem marker944 : Index "stat_switch_default_8" (some ("stat_switch_default_8",1,false)) [] := by decide +kernel
theorem marker945 : Index "stat_switch_default_A_1" none [] := by decide +kernel
theorem marker946 : Index "stat_switch_default_A_2" (some ("stat_switch_default_A_2",0,true)) [] := by decide +kernel
theorem marker947 : Index "stat_switch_default_A_3" none [] := by decide +kernel
theorem marker948 : Index "stat_switch_default_A_4" none [] := by decide +kernel
theorem marker949 : Index "stat_switch_default_A_5" (some ("stat_switch_default_A_5",1,false)) [] := by decide +kernel
theorem marker950 : Index "stat_switch_default_B_1" none [] := by decide +kernel
theorem marker951 : Index "stat_switch_default_B_2" (some ("stat_switch_default_B_2",0,true)) [] := by decide +kernel
theorem marker952 : Index "stat_switch_default_B_3" none [] := by decide +kernel
theorem marker953 : Index "stat_switch_default_B_4" (some ("stat_switch_default_B_4",0,false)) [] := by decide +kernel
theorem marker954 : Index "stat_switch_nodefault_1" none [] := by decide +kernel
theorem marker955 : Index "stat_switch_nodefault_2" (some ("stat_switch_nodefault_2",0,true)) [] := by decide +kernel
theorem marker956 : Index "stat_switch_nodefault_3" none [] := by decide +kernel
theorem marker957 : Index "stat_switch_nodefault_4" (some ("stat_switch_nodefault_4",0,false)) [] := by decide +kernel
theorem marker958 : Index "stat_switch_nodefault_5" none [] := by decide +kernel
theorem marker959 : Index "stat_switch_nodefault_6" (some ("stat_switch_nodefault_6",1,false)) [] := by decide +kernel
theorem marker961 : Index "stat_throw_1" (some ("stat_throw_1",0,true)) [] := by decide +kernel
theorem marker963 : Index "stat_try_1" (some ("stat_try_1",0,false)) [] := by decide +kernel
theorem marker964 : Index "stat_try_2" (some ("stat_try_2",0,false)) [] := by decide +kernel
theorem marker965 : Index "stat_try_3" (some ("stat_try_3",0,false)) [] := by decide +kernel
theorem marker966 : Index "stat_try_4" none [] := by decide +kernel
theorem marker967 : Index "stat_try_5" (some ("stat_try_5",1,false)) [] := by decide +kernel
theorem marker968 : Index "stat_var_decl" none [] := by decide +kernel
theorem marker969 : Index "stat_var_decl_1" (some ("stat_var_decl_1",0,false)) [] := by decide +kernel
theorem marker970 : Index "stat_var_decl_item" none [] := by decide +kernel
theorem marker971 : Index "stat_var_decl_item_1" (some ("stat_var_decl_item_1",1,true)) [] := by decide +kernel
theorem marker972 : Index "stat_var_decl_item_2" (some ("stat_var_decl_item_2",2,true)) [] := by decide +kernel
theorem marker973 : Index "stat_var_decl_item_3" (some ("stat_var_decl_item_3",1,false)) [] := by decide +kernel
theorem marker975 : Index "stat_while_1" none [] := by decide +kernel
theorem marker976 : Index "stat_while_2" (some ("stat_while_2",4,true)) [] := by decide +kernel
theorem marker977 : Index "stat_while_3" (some ("stat_while_3",4,false)) [] := by decide +kernel
theorem marker978 : Index "stat_while_4" none [] := by decide +kernel
theorem marker979 : Index "stat_while_5" none [] := by decide +kernel
theorem marker980 : Index "stat_while_6" none [] := by decide +kernel
theorem marker982 : Index "stat_with_1" (some ("stat_with_1",1,true)) [] := by decide +kernel
end JsProof.JSCert.Typed.Reach
