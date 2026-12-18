fn main() {
    let icon: Vec<u8> = include_str!("icon.hex")
        .split_whitespace()
        .map(|byte| u8::from_str_radix(byte, 16).expect("invalid icon byte"))
        .collect();
    std::fs::create_dir_all("icons").expect("create icon directory");
    std::fs::write("icons/icon.png", icon).expect("write the application icon");
    println!("cargo:rerun-if-changed=icon.hex");
    tauri_build::build();
}
