import Test262TypedSortStableWindow
import Test262TypedIndexFacts

/-!
A reusable table of canonical nonnegative decimal property keys from 256 through 1023. Each entry runs the full StringToNumber and NumberToString round trip, checks the binary64 integer, and excludes negative zero. Kernel reductions stop at independent eight-key equalities.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedDense
open TypedSortStable (Covers combine)
open TypedIndices.Scalar (checkedKey)
set_option maxHeartbeats 1300000

private theorem index256_8 : Covers checkedKey 256 8 := ⟨by kernel_rfl⟩
private theorem index264_8 : Covers checkedKey 264 8 := ⟨by kernel_rfl⟩
private theorem index272_8 : Covers checkedKey 272 8 := ⟨by kernel_rfl⟩
private theorem index280_8 : Covers checkedKey 280 8 := ⟨by kernel_rfl⟩
private theorem index288_8 : Covers checkedKey 288 8 := ⟨by kernel_rfl⟩
private theorem index296_8 : Covers checkedKey 296 8 := ⟨by kernel_rfl⟩
private theorem index304_8 : Covers checkedKey 304 8 := ⟨by kernel_rfl⟩
private theorem index312_8 : Covers checkedKey 312 8 := ⟨by kernel_rfl⟩
private theorem index320_8 : Covers checkedKey 320 8 := ⟨by kernel_rfl⟩
private theorem index328_8 : Covers checkedKey 328 8 := ⟨by kernel_rfl⟩
private theorem index336_8 : Covers checkedKey 336 8 := ⟨by kernel_rfl⟩
private theorem index344_8 : Covers checkedKey 344 8 := ⟨by kernel_rfl⟩
private theorem index352_8 : Covers checkedKey 352 8 := ⟨by kernel_rfl⟩
private theorem index360_8 : Covers checkedKey 360 8 := ⟨by kernel_rfl⟩
private theorem index368_8 : Covers checkedKey 368 8 := ⟨by kernel_rfl⟩
private theorem index376_8 : Covers checkedKey 376 8 := ⟨by kernel_rfl⟩
private theorem index384_8 : Covers checkedKey 384 8 := ⟨by kernel_rfl⟩
private theorem index392_8 : Covers checkedKey 392 8 := ⟨by kernel_rfl⟩
private theorem index400_8 : Covers checkedKey 400 8 := ⟨by kernel_rfl⟩
private theorem index408_8 : Covers checkedKey 408 8 := ⟨by kernel_rfl⟩
private theorem index416_8 : Covers checkedKey 416 8 := ⟨by kernel_rfl⟩
private theorem index424_8 : Covers checkedKey 424 8 := ⟨by kernel_rfl⟩
private theorem index432_8 : Covers checkedKey 432 8 := ⟨by kernel_rfl⟩
private theorem index440_8 : Covers checkedKey 440 8 := ⟨by kernel_rfl⟩
private theorem index448_8 : Covers checkedKey 448 8 := ⟨by kernel_rfl⟩
private theorem index456_8 : Covers checkedKey 456 8 := ⟨by kernel_rfl⟩
private theorem index464_8 : Covers checkedKey 464 8 := ⟨by kernel_rfl⟩
private theorem index472_8 : Covers checkedKey 472 8 := ⟨by kernel_rfl⟩
private theorem index480_8 : Covers checkedKey 480 8 := ⟨by kernel_rfl⟩
private theorem index488_8 : Covers checkedKey 488 8 := ⟨by kernel_rfl⟩
private theorem index496_8 : Covers checkedKey 496 8 := ⟨by kernel_rfl⟩
private theorem index504_8 : Covers checkedKey 504 8 := ⟨by kernel_rfl⟩
private theorem index512_8 : Covers checkedKey 512 8 := ⟨by kernel_rfl⟩
private theorem index520_8 : Covers checkedKey 520 8 := ⟨by kernel_rfl⟩
private theorem index528_8 : Covers checkedKey 528 8 := ⟨by kernel_rfl⟩
private theorem index536_8 : Covers checkedKey 536 8 := ⟨by kernel_rfl⟩
private theorem index544_8 : Covers checkedKey 544 8 := ⟨by kernel_rfl⟩
private theorem index552_8 : Covers checkedKey 552 8 := ⟨by kernel_rfl⟩
private theorem index560_8 : Covers checkedKey 560 8 := ⟨by kernel_rfl⟩
private theorem index568_8 : Covers checkedKey 568 8 := ⟨by kernel_rfl⟩
private theorem index576_8 : Covers checkedKey 576 8 := ⟨by kernel_rfl⟩
private theorem index584_8 : Covers checkedKey 584 8 := ⟨by kernel_rfl⟩
private theorem index592_8 : Covers checkedKey 592 8 := ⟨by kernel_rfl⟩
private theorem index600_8 : Covers checkedKey 600 8 := ⟨by kernel_rfl⟩
private theorem index608_8 : Covers checkedKey 608 8 := ⟨by kernel_rfl⟩
private theorem index616_8 : Covers checkedKey 616 8 := ⟨by kernel_rfl⟩
private theorem index624_8 : Covers checkedKey 624 8 := ⟨by kernel_rfl⟩
private theorem index632_8 : Covers checkedKey 632 8 := ⟨by kernel_rfl⟩
private theorem index640_8 : Covers checkedKey 640 8 := ⟨by kernel_rfl⟩
private theorem index648_8 : Covers checkedKey 648 8 := ⟨by kernel_rfl⟩
private theorem index656_8 : Covers checkedKey 656 8 := ⟨by kernel_rfl⟩
private theorem index664_8 : Covers checkedKey 664 8 := ⟨by kernel_rfl⟩
private theorem index672_8 : Covers checkedKey 672 8 := ⟨by kernel_rfl⟩
private theorem index680_8 : Covers checkedKey 680 8 := ⟨by kernel_rfl⟩
private theorem index688_8 : Covers checkedKey 688 8 := ⟨by kernel_rfl⟩
private theorem index696_8 : Covers checkedKey 696 8 := ⟨by kernel_rfl⟩
private theorem index704_8 : Covers checkedKey 704 8 := ⟨by kernel_rfl⟩
private theorem index712_8 : Covers checkedKey 712 8 := ⟨by kernel_rfl⟩
private theorem index720_8 : Covers checkedKey 720 8 := ⟨by kernel_rfl⟩
private theorem index728_8 : Covers checkedKey 728 8 := ⟨by kernel_rfl⟩
private theorem index736_8 : Covers checkedKey 736 8 := ⟨by kernel_rfl⟩
private theorem index744_8 : Covers checkedKey 744 8 := ⟨by kernel_rfl⟩
private theorem index752_8 : Covers checkedKey 752 8 := ⟨by kernel_rfl⟩
private theorem index760_8 : Covers checkedKey 760 8 := ⟨by kernel_rfl⟩
private theorem index768_8 : Covers checkedKey 768 8 := ⟨by kernel_rfl⟩
private theorem index776_8 : Covers checkedKey 776 8 := ⟨by kernel_rfl⟩
private theorem index784_8 : Covers checkedKey 784 8 := ⟨by kernel_rfl⟩
private theorem index792_8 : Covers checkedKey 792 8 := ⟨by kernel_rfl⟩
private theorem index800_8 : Covers checkedKey 800 8 := ⟨by kernel_rfl⟩
private theorem index808_8 : Covers checkedKey 808 8 := ⟨by kernel_rfl⟩
private theorem index816_8 : Covers checkedKey 816 8 := ⟨by kernel_rfl⟩
private theorem index824_8 : Covers checkedKey 824 8 := ⟨by kernel_rfl⟩
private theorem index832_8 : Covers checkedKey 832 8 := ⟨by kernel_rfl⟩
private theorem index840_8 : Covers checkedKey 840 8 := ⟨by kernel_rfl⟩
private theorem index848_8 : Covers checkedKey 848 8 := ⟨by kernel_rfl⟩
private theorem index856_8 : Covers checkedKey 856 8 := ⟨by kernel_rfl⟩
private theorem index864_8 : Covers checkedKey 864 8 := ⟨by kernel_rfl⟩
private theorem index872_8 : Covers checkedKey 872 8 := ⟨by kernel_rfl⟩
private theorem index880_8 : Covers checkedKey 880 8 := ⟨by kernel_rfl⟩
private theorem index888_8 : Covers checkedKey 888 8 := ⟨by kernel_rfl⟩
private theorem index896_8 : Covers checkedKey 896 8 := ⟨by kernel_rfl⟩
private theorem index904_8 : Covers checkedKey 904 8 := ⟨by kernel_rfl⟩
private theorem index912_8 : Covers checkedKey 912 8 := ⟨by kernel_rfl⟩
private theorem index920_8 : Covers checkedKey 920 8 := ⟨by kernel_rfl⟩
private theorem index928_8 : Covers checkedKey 928 8 := ⟨by kernel_rfl⟩
private theorem index936_8 : Covers checkedKey 936 8 := ⟨by kernel_rfl⟩
private theorem index944_8 : Covers checkedKey 944 8 := ⟨by kernel_rfl⟩
private theorem index952_8 : Covers checkedKey 952 8 := ⟨by kernel_rfl⟩
private theorem index960_8 : Covers checkedKey 960 8 := ⟨by kernel_rfl⟩
private theorem index968_8 : Covers checkedKey 968 8 := ⟨by kernel_rfl⟩
private theorem index976_8 : Covers checkedKey 976 8 := ⟨by kernel_rfl⟩
private theorem index984_8 : Covers checkedKey 984 8 := ⟨by kernel_rfl⟩
private theorem index992_8 : Covers checkedKey 992 8 := ⟨by kernel_rfl⟩
private theorem index1000_8 : Covers checkedKey 1000 8 := ⟨by kernel_rfl⟩
private theorem index1008_8 : Covers checkedKey 1008 8 := ⟨by kernel_rfl⟩
private theorem index1016_8 : Covers checkedKey 1016 8 := ⟨by kernel_rfl⟩

private theorem index256_16 : Covers checkedKey 256 16 := combine index256_8 index264_8
private theorem index272_16 : Covers checkedKey 272 16 := combine index272_8 index280_8
private theorem index288_16 : Covers checkedKey 288 16 := combine index288_8 index296_8
private theorem index304_16 : Covers checkedKey 304 16 := combine index304_8 index312_8
private theorem index320_16 : Covers checkedKey 320 16 := combine index320_8 index328_8
private theorem index336_16 : Covers checkedKey 336 16 := combine index336_8 index344_8
private theorem index352_16 : Covers checkedKey 352 16 := combine index352_8 index360_8
private theorem index368_16 : Covers checkedKey 368 16 := combine index368_8 index376_8
private theorem index384_16 : Covers checkedKey 384 16 := combine index384_8 index392_8
private theorem index400_16 : Covers checkedKey 400 16 := combine index400_8 index408_8
private theorem index416_16 : Covers checkedKey 416 16 := combine index416_8 index424_8
private theorem index432_16 : Covers checkedKey 432 16 := combine index432_8 index440_8
private theorem index448_16 : Covers checkedKey 448 16 := combine index448_8 index456_8
private theorem index464_16 : Covers checkedKey 464 16 := combine index464_8 index472_8
private theorem index480_16 : Covers checkedKey 480 16 := combine index480_8 index488_8
private theorem index496_16 : Covers checkedKey 496 16 := combine index496_8 index504_8
private theorem index512_16 : Covers checkedKey 512 16 := combine index512_8 index520_8
private theorem index528_16 : Covers checkedKey 528 16 := combine index528_8 index536_8
private theorem index544_16 : Covers checkedKey 544 16 := combine index544_8 index552_8
private theorem index560_16 : Covers checkedKey 560 16 := combine index560_8 index568_8
private theorem index576_16 : Covers checkedKey 576 16 := combine index576_8 index584_8
private theorem index592_16 : Covers checkedKey 592 16 := combine index592_8 index600_8
private theorem index608_16 : Covers checkedKey 608 16 := combine index608_8 index616_8
private theorem index624_16 : Covers checkedKey 624 16 := combine index624_8 index632_8
private theorem index640_16 : Covers checkedKey 640 16 := combine index640_8 index648_8
private theorem index656_16 : Covers checkedKey 656 16 := combine index656_8 index664_8
private theorem index672_16 : Covers checkedKey 672 16 := combine index672_8 index680_8
private theorem index688_16 : Covers checkedKey 688 16 := combine index688_8 index696_8
private theorem index704_16 : Covers checkedKey 704 16 := combine index704_8 index712_8
private theorem index720_16 : Covers checkedKey 720 16 := combine index720_8 index728_8
private theorem index736_16 : Covers checkedKey 736 16 := combine index736_8 index744_8
private theorem index752_16 : Covers checkedKey 752 16 := combine index752_8 index760_8
private theorem index768_16 : Covers checkedKey 768 16 := combine index768_8 index776_8
private theorem index784_16 : Covers checkedKey 784 16 := combine index784_8 index792_8
private theorem index800_16 : Covers checkedKey 800 16 := combine index800_8 index808_8
private theorem index816_16 : Covers checkedKey 816 16 := combine index816_8 index824_8
private theorem index832_16 : Covers checkedKey 832 16 := combine index832_8 index840_8
private theorem index848_16 : Covers checkedKey 848 16 := combine index848_8 index856_8
private theorem index864_16 : Covers checkedKey 864 16 := combine index864_8 index872_8
private theorem index880_16 : Covers checkedKey 880 16 := combine index880_8 index888_8
private theorem index896_16 : Covers checkedKey 896 16 := combine index896_8 index904_8
private theorem index912_16 : Covers checkedKey 912 16 := combine index912_8 index920_8
private theorem index928_16 : Covers checkedKey 928 16 := combine index928_8 index936_8
private theorem index944_16 : Covers checkedKey 944 16 := combine index944_8 index952_8
private theorem index960_16 : Covers checkedKey 960 16 := combine index960_8 index968_8
private theorem index976_16 : Covers checkedKey 976 16 := combine index976_8 index984_8
private theorem index992_16 : Covers checkedKey 992 16 := combine index992_8 index1000_8
private theorem index1008_16 : Covers checkedKey 1008 16 := combine index1008_8 index1016_8

private theorem index256_32 : Covers checkedKey 256 32 := combine index256_16 index272_16
private theorem index288_32 : Covers checkedKey 288 32 := combine index288_16 index304_16
private theorem index320_32 : Covers checkedKey 320 32 := combine index320_16 index336_16
private theorem index352_32 : Covers checkedKey 352 32 := combine index352_16 index368_16
private theorem index384_32 : Covers checkedKey 384 32 := combine index384_16 index400_16
private theorem index416_32 : Covers checkedKey 416 32 := combine index416_16 index432_16
private theorem index448_32 : Covers checkedKey 448 32 := combine index448_16 index464_16
private theorem index480_32 : Covers checkedKey 480 32 := combine index480_16 index496_16
private theorem index512_32 : Covers checkedKey 512 32 := combine index512_16 index528_16
private theorem index544_32 : Covers checkedKey 544 32 := combine index544_16 index560_16
private theorem index576_32 : Covers checkedKey 576 32 := combine index576_16 index592_16
private theorem index608_32 : Covers checkedKey 608 32 := combine index608_16 index624_16
private theorem index640_32 : Covers checkedKey 640 32 := combine index640_16 index656_16
private theorem index672_32 : Covers checkedKey 672 32 := combine index672_16 index688_16
private theorem index704_32 : Covers checkedKey 704 32 := combine index704_16 index720_16
private theorem index736_32 : Covers checkedKey 736 32 := combine index736_16 index752_16
private theorem index768_32 : Covers checkedKey 768 32 := combine index768_16 index784_16
private theorem index800_32 : Covers checkedKey 800 32 := combine index800_16 index816_16
private theorem index832_32 : Covers checkedKey 832 32 := combine index832_16 index848_16
private theorem index864_32 : Covers checkedKey 864 32 := combine index864_16 index880_16
private theorem index896_32 : Covers checkedKey 896 32 := combine index896_16 index912_16
private theorem index928_32 : Covers checkedKey 928 32 := combine index928_16 index944_16
private theorem index960_32 : Covers checkedKey 960 32 := combine index960_16 index976_16
private theorem index992_32 : Covers checkedKey 992 32 := combine index992_16 index1008_16

private theorem index256_64 : Covers checkedKey 256 64 := combine index256_32 index288_32
private theorem index320_64 : Covers checkedKey 320 64 := combine index320_32 index352_32
private theorem index384_64 : Covers checkedKey 384 64 := combine index384_32 index416_32
private theorem index448_64 : Covers checkedKey 448 64 := combine index448_32 index480_32
private theorem index512_64 : Covers checkedKey 512 64 := combine index512_32 index544_32
private theorem index576_64 : Covers checkedKey 576 64 := combine index576_32 index608_32
private theorem index640_64 : Covers checkedKey 640 64 := combine index640_32 index672_32
private theorem index704_64 : Covers checkedKey 704 64 := combine index704_32 index736_32
private theorem index768_64 : Covers checkedKey 768 64 := combine index768_32 index800_32
private theorem index832_64 : Covers checkedKey 832 64 := combine index832_32 index864_32
private theorem index896_64 : Covers checkedKey 896 64 := combine index896_32 index928_32
private theorem index960_64 : Covers checkedKey 960 64 := combine index960_32 index992_32

private theorem index256_128 : Covers checkedKey 256 128 := combine index256_64 index320_64
private theorem index384_128 : Covers checkedKey 384 128 := combine index384_64 index448_64
private theorem index512_128 : Covers checkedKey 512 128 := combine index512_64 index576_64
private theorem index640_128 : Covers checkedKey 640 128 := combine index640_64 index704_64
private theorem index768_128 : Covers checkedKey 768 128 := combine index768_64 index832_64
private theorem index896_128 : Covers checkedKey 896 128 := combine index896_64 index960_64

theorem index256_256 : Covers checkedKey 256 256 := combine index256_128 index384_128
theorem index512_256 : Covers checkedKey 512 256 := combine index512_128 index640_128
theorem index768_256 : Covers checkedKey 768 256 := combine index768_128 index896_128

theorem window : Covers checkedKey 256 768 :=
  combine index256_256 (combine index512_256 index768_256)

end JsProof.Test262.SmTypedDense
