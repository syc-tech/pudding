#![cfg_attr(target_os = "windows", windows_subsystem = "windows")]

use tauri::{Url, WebviewUrl, WebviewWindowBuilder};

fn main() {
    let url = std::env::args()
        .nth(1)
        .and_then(|arg| Url::parse(&arg).ok())
        .filter(|u| {
            u.scheme() == "http"
                && u.host_str() == Some("127.0.0.1")
                && u.port().is_some()
                && u.username().is_empty()
                && u.password().is_none()
                && u.path() == "/"
                && u.query().is_none()
                && u.fragment().is_none()
        })
        .expect("expected the local Pudding Cups node URL");
    tauri::Builder::default()
        .setup(move |app| {
            let origin = url.origin();
            WebviewWindowBuilder::new(app, "workspace", WebviewUrl::External(url))
                .title("Pudding Cups")
                .inner_size(1080.0, 760.0)
                .min_inner_size(540.0, 420.0)
                .on_navigation(move |target| target.origin() == origin)
                .build()?;
            Ok(())
        })
        .run(tauri::generate_context!())
        .expect("could not open the Pudding Cups desktop window");
}
